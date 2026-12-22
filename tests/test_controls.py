"""`principia controls`: the cheap-test harness replays the known facts of docs/CONTROLS.md (regressions) and
reports "breaks" on negative controls."""
import json
import pathlib

import pytest

from principia.controls import adapters as A, checks, cli, registry as R

DATA = pathlib.Path(__file__).resolve().parent / "data"
STAGE1 = str(DATA / "controls_stage1_subset.tsv")
LEAVES = str(DATA / "controls_pair_leaves_a6.txt")


@pytest.fixture(scope="module")
def chain():
    return A.load(STAGE1, "chain")


def run(cid, kind, cand, **kw):
    return A.run(R.get(cid), kind, cand, **kw)


# ---------------------------------------------------------------- registry


def test_every_controls_row_is_automatic_or_manual():
    covered = {r for c in R.CONTROLS.values() for r in c.rows} | set(R.MANUAL)
    assert set(range(1, 20)) <= covered


def test_known_cycles_are_found():
    for c in R.CONTROLS.values():
        if c.facts.get("cycles") and c.label_spec == "cycle":
            found = {c.world.cycle_of(n) for n in range(1, 3000)}
            assert set(c.facts["cycles"]) <= found, c.id


def test_3x5_persistent_minimum_347_is_reached():
    w = R.get("w5").world
    assert w.cycle_of(347) == 347 and sum(w.cycle_of(n) == 347 for n in range(1, 1 << 12, 2)) > 0


@pytest.mark.parametrize("cid,top", [("pm17-w-1", 2), ("pm23-w5", 2), ("pm5-w-1", 3)])
def test_persistent_minimum_entrances(cid, top):
    # 3x-1 m=17: 23 and 91; 3x+5 m=23: 29 and 121; 3x-1 m=5: 107 and 427 (after the in-cycle entrance 7)
    c = R.get(cid)
    lab, cnt = c.label(), {}
    for n in range(lab.arg + 1, 1 << 13):
        e = lab(c.world, n)[1]
        if e is not None:
            cnt[e] = cnt.get(e, 0) + 1
    best = sorted(cnt, key=cnt.get, reverse=True)[:top]
    assert set(c.facts["entrances"]) <= set(best)


def test_select_by_row():
    assert {c.id for c in R.select("row:19")} == {"plant5", "pm17-w-1", "pm5-w-1", "pm23-w5"}
    with pytest.raises(KeyError):
        R.select("nope")


# ---------------------------------------------------------------- (b) chain: the fee tower (Dingus65)


def test_plant5_fails_visits5_at_2386_not_at_7570(chain):
    for cid in ("plant5", "visits5"):
        r = run(cid, "chain", chain, samples=120)
        assert r["verdict"] == "blind" and r["counts"]["mech_fail"] == 0 and r["counts"]["unsound"] == 0
        assert r["witness"].startswith("least failed buyer 2386 ")
    c = R.get("plant5")
    assert c.label()(c.world, 7570) == c.label()(c.world, 9 * 7570 - 1)


def test_chain_baseline_holds_and_3x5_transfers(chain):
    assert run("collatz", "chain", chain, samples=120)["verdict"] == "holds"
    r = run("w5", "chain", chain, samples=60)                      # 2-adic transfer: identities hold verbatim
    assert r["mode"] == "scaled" and r["verdict"] == "blind"
    assert r["counts"]["mech_fail"] == 0 and r["counts"]["failed"] > 0 and r["counts"]["neg_t"] > 0


def test_chain_negative_controls_break(chain):
    assert run("5x+1", "chain", chain, samples=20)["verdict"] == "breaks"
    bad = json.loads(json.dumps(chain))
    for lf in bad["leaves"]:
        lf["hops"][0]["c"] += lf["s"]                              # shift the first helper by one class step
    r = run("collatz", "chain", bad, samples=20)
    assert r["verdict"] == "breaks" and "hop 0 entry" in r["witness"]
    with pytest.raises(ValueError):
        A.load(STAGE1, "chain", {"clock": 7, "modulus": 1000})       # 2^7 does not divide the modulus


# ---------------------------------------------------------------- (a) identity

IDENT = {"rows": [{"x": [4, 8], "i": 3, "y": [5, 8], "j": 3}]}    # T^3(8t+4) = 3t+2 = T^3(8t+5)


def test_identity_transfers_to_scaled_worlds_and_breaks_literally():
    r = run("collatz", "identity", IDENT)
    assert r["verdict"] == "holds" and r["counts"]["symbolic"] == 1
    r = run("w5", "identity", IDENT)
    assert r["verdict"] == "blind" and r["counts"]["symbolic"] == 1 and r["mode"] == "scaled"
    assert run("w5", "identity", IDENT, mode="literal")["verdict"] == "breaks"
    assert run("5x+1", "identity", IDENT)["verdict"] == "breaks"
    assert run("5x+1", "identity", IDENT, mode="scaled")["verdict"] == "n.a."
    false = {"rows": [{"x": [4, 8], "i": 3, "y": [5, 8], "j": 2}]}
    r = run("collatz", "identity", false)
    assert r["verdict"] == "breaks" and r["witness"].startswith("row 0 t=0")


def test_identity_tsv(tmp_path):
    p = tmp_path / "id.tsv"
    p.write_text("# xc xs i yc ys j\n4 8 3 5 8 3\n")
    assert list(A.identity_rows(A.load(str(p), "identity"))) == IDENT["rows"]   # streamed, not loaded


# ---------------------------------------------------------------- (c) pair: the last line (Dingus66)


def test_pair_3x5_merged_share_zero():
    cand = {"a": 6, "leaves_file": LEAVES}
    r = run("w5", "pair", cand, samples=500, depth=8)
    assert r["counts"]["merge_share_k8"] == 0.0 and r["verdict"] == "breaks" and r["counts"]["failed"] > 0
    r = run("collatz", "pair", cand, samples=500, depth=8)
    assert r["verdict"] == "holds" and r["counts"]["merge_share_k8"] > 0 and r["counts"]["leaf_checks_failed"] == 0
    r = run("w-1", "pair", {"a": 6}, samples=500, depth=8)        # offsets always divisible by -1: merges, but blind
    assert r["counts"]["merge_share_k8"] > 0 and r["verdict"] == "blind"


def test_pair_q_at_7570_class():
    cand = {"class": [7570, 9216], "arms": [[1, 0], [9, -1]]}
    r = run("plant5", "pair", cand, samples=300)
    assert r["counts"]["failed"] > 0 and r["verdict"] == "blind"


# ---------------------------------------------------------------- (d) density


def test_density_5x1_breaks_linear_predecessor_bound():
    cand = {"quantity": "reach", "bound": ">=", "f": "0.3*x", "xmin": 256}
    assert run("5x+1", "density", cand, samples=3)["verdict"] == "breaks"
    assert run("collatz", "density", cand, samples=3)["verdict"] == "holds"
    assert run("planted3", "density", cand, samples=3)["verdict"] == "blind"     # 1/3 of starts diverge: still >= 0.3x
    r = run("planted3", "density", {"quantity": "fail", "bound": ">=", "f": "x/4", "xmin": 256}, samples=3)
    assert r["verdict"] == "sees"


def test_formula_is_safe():
    assert A.formula("2*log2(x)+sqrt(x)")(16) == 12
    with pytest.raises(ValueError):
        A.formula("__import__('os')")


# ---------------------------------------------------------------- row 3 and the CLI


def test_rational_cycle():
    r = checks.rational_cycle("10")
    assert r["x"] == "1" and r["integral"] and r["orbit_follows_word"]
    assert checks.rational_cycle("110", d=-1)["x"] == "5"                          # the 3x-1 cycle 5 -> 7 -> 10
    r = checks.rational_cycle("1110", d=5)
    assert not r["integral"] and r["d_min"] == 11 and checks.rational_cycle("1110", d=11)["integral"]


def test_cli_run_and_matrix(capsys):
    assert cli.main(["run", "plant5", "--kind", "chain", "--input", STAGE1, "--samples", "40"]) == 0
    out = capsys.readouterr().out
    assert out.startswith("plant5") and "blind" in out and "2386" in out
    assert cli.main(["matrix", "--kind", "identity", "--input", str(DATA / "controls_identity.json"),
                     "--samples", "20"]) == 0
    m = json.loads(capsys.readouterr().out)
    assert set(m["cells"]) == set(R.CONTROLS) and m["cells"]["collatz"]["verdict"] == "holds"
    assert cli.main(["run", "nope", "--kind", "identity", "--input", STAGE1]) == 2


def test_planted341_label_small_n():
    c = R.get("planted341")
    lab, w = c.label(), c.world
    pend = {n for n in range(1, 1 << 12) if lab(w, n) == "pending"}
    assert {341, 682} <= pend and 113 not in pend
    # 113 -> 340 -> 170 -> 85 -> 256 -> ... -> 1: never meets 341, so it arrives
    assert lab(w, 113) == 1 and lab(w, 85) == 1
    # a start is pending iff its orbit hits 341 (tree of 341), checked by direct iteration
    def hits(n):
        while n != 1:
            if n == 341:
                return True
            n = n // 2 if n % 2 == 0 else 3 * n + 1
        return False
    assert all((lab(w, n) == "pending") == hits(n) for n in range(1, 3000))
    assert R.select("row:23")[0].id == "planted341"


def test_pair_failed_names_world_and_witness():
    r = run("w5", "pair", {"a": 6}, samples=200, depth=6)
    txt = (r["note"] or "") + (r["witness"] or "")
    assert r["counts"]["failed"] and "world w5, n=" in txt and "failed = " in txt and "different fates" in txt


# ---------------------------------------------------------------- planted maps of the harmonic criterion (#469)


def _T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def _iterates(cid: str, n: int, k: int) -> list[int]:
    w = R.get(cid).world
    return [w.iterate(n, i) for i in range(k + 1)]


def test_plant5_changes_only_5() -> None:
    w = R.get("plant5").world
    assert w.step(5) == 10 and _iterates("plant5", 3, 3) == [3, 5, 10, 5]
    assert all(w.step(n) == _T(n) for n in range(1, 5000) if n != 5)


@pytest.mark.parametrize("cid,m", [("ray5", 5), ("ray20", 20)])
def test_escape_ray(cid: str, m: int) -> None:
    w = R.get(cid).world
    changed = [n for n in range(1, m << 11) if w.step(n) != _T(n)]
    assert changed == [m << a for a in range(11)]
    assert _iterates(cid, m, 3) == [m, 2 * m, 4 * m, 8 * m]
    assert w.cycle_of(m) == "div" and w.cycle_of(85) == 1 and not w.pure and w.scale is None
    if m == 20:
        assert all(w.step(n) == _T(n) for n in range(1, 5000, 2))


def test_ray_labels_match_plant5() -> None:
    """n-83136719bc: ray5 has plant5's reach-1 label; ray20 differs from it only on {5, 10} u {3*2^a}."""
    plant, ray5, ray20 = (R.get(c).world for c in ("plant5", "ray5", "ray20"))
    ns = range(1, 3000)
    assert all((ray5.cycle_of(n) == 1) == (plant.cycle_of(n) == 1) for n in ns)
    diff = [n for n in ns if (ray5.cycle_of(n) == 1) != (ray20.cycle_of(n) == 1)]
    assert diff == sorted({5, 10} | {3 << a for a in range(10)})


def test_swap_flips_the_one_on_the_planted_orbit() -> None:
    w = R.get("swap").world
    assert _iterates("swap", 7, 5) == [7, 11, 17, 25, 37, 55]
    changed = [n for n in range(1, 300) if w.step(n) != _T(n)]
    assert changed == [17, 25, 37, 125, 281]
    assert all(w.step(n) == (3 * n - 1) // 2 for n in changed)
    assert w.cycle_of(17) == "div" and w.cycle_of(5) == 1


def test_density_template_formula_uses_bare_log() -> None:
    A.formula("x / log(x)")
    with pytest.raises(ValueError, match=r"write log\(x\), not math\.log\(x\)"):
        A.formula("x / math.log(x)")
    assert "not math.log(x)" in cli.check.template("density")


# ---------------------------------------------------------------- row 50: the 3x+1091 transported control


def test_w1091_second_cycle_through_77213() -> None:
    w = R.get("w1091").world
    path, cyc = w.orbit(77213)
    assert path == [] and cyc is not None and min(cyc) == 77213
    assert len(cyc) == 130 and sum(x % 2 for x in cyc) == 82
    assert (2**130 - 3**82) % 1091 == 0


def test_w1091_every_start_below_77213_prime_to_d_reaches_1() -> None:
    c = R.get("w1091")
    assert c.facts["floor"] == 15 * 1091 < 77213
    assert not c.admits(2182) and c.admits(77213)
    one = c.world.cycle_of(1)  # the cycle of 1 (least element 11)
    assert one == 11 and all(c.world.cycle_of(n) == one for n in range(1, 77213) if c.admits(n))
    assert c.world.cycle_of(77213) == 77213


def test_w1091_pair_is_transported_not_copied_by_shape() -> None:
    r = run("w1091", "pair", {"arms": [[1, 0], [3, 2]]}, samples=1500, depth=8)
    assert r["mode"] == "scaled" and r["verdict"] == "holds" and r["counts"]["instances"] == 1499  # n = 1091 skipped
    r = run("w1091", "pair", {"arms": [[1, 0], [3, 2182]]}, samples=300)
    assert r["mode"] == "literal" and r["verdict"] == "holds" and "WARNING" not in (r["witness"] or "")


def test_shape_copied_pair_warns_loudly() -> None:
    bad = {"arms": [[1, 0], [3, 547]]}
    r = run("w1091", "pair", bad, samples=300)
    assert r["verdict"] == "breaks" and r["witness"].startswith("WARNING: SHAPE-COPIED PAIR (n, 3n+547)")
    assert "NEVER MERGES" in r["witness"] and "(n, 3n+2182)" in r["witness"]
    # the d=1 pair forced literally is the same mistake
    r = run("w1091", "pair", {"arms": [[1, 0], [3, 2]]}, mode="literal", samples=100)
    assert r["verdict"] == "breaks" and "(n, 3n+2182)" in r["witness"]
    assert A.shape_warning(R.get("collatz"), bad["arms"]) is None
    assert A.shape_warning(R.get("w-1"), bad["arms"]) is None


def test_shape_copied_pair_never_merges_on_a_residue_class() -> None:
    w = R.get("w1091").world
    for const, merges in ((547, False), (2182, True)):
        got = False
        for r0 in range(1 << 8):
            u, _ = A.maps.forced_orbit(w.map, r0, 1 << 8, cap=8)
            v, _ = A.maps.forced_orbit(w.map, 3 * r0 + const, 3 << 8, cap=8)
            got = got or any(x == y for x, y in zip(u, v))
        assert got is merges, const


def test_w1091_density_counts_only_starts_prime_to_d() -> None:
    cand = {"quantity": "fail", "bound": "<=", "f": "0", "xmin": 4096}
    r = run("w1091", "density", cand, samples=2)  # multiples of 1091 fall in 1091's own cycle: not counted
    assert r["verdict"] == "holds" and r["counts"]["fail_at_xmax"] == 0


@pytest.mark.parametrize("mode,warned", [("auto", True), ("scaled", False)])
def test_cli_shape_warning_on_stderr(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture, mode: str, warned: bool) -> None:
    p = tmp_path / "bad.json"
    p.write_text(json.dumps({"arms": [[1, 0], [3, 547]]}))
    argv = ["run", "w1091,w5", "--kind", "pair", "--input", str(p), "--samples", "50", "--in-process", "--mode", mode]
    assert cli.main(argv) == 0
    err = capsys.readouterr().err
    assert ("SHAPE-COPIED PAIR (n, 3n+547)" in err and "[w1091, w5]" in err) is warned
