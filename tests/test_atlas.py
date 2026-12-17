"""atlas source: release sync (mocked), record mapping, links, search, export policy."""
import hashlib
import json

import pytest

from principia import atlas, lit, unified_export

Z_HEAD = "id,kind,origin,title,statement,dependencies,obstruction,quantity,threshold,domain,assessment_level,prospect," \
         "reason,group_key,family,scope,layer,group,status,source,line,links,refs,path,parent\n"
Z = (Z_HEAD
     + 'D1,bound,implicit,Zero failures at the Sparse price,"Prove F(X)<1 for request 2828.",Uses n-0123456789 and '
       'arXiv:2111.02635,Unpaid cells,F(X),<1,All b,Individual estimate,1.5,Compatible with moments,A1,Sparse family,full,'
       'Combined,Active,Inferred on paper,https://x.test/a,P1.2,,D2 L-aa,,\n'
     + 'L-aa,structural,explicit,Foo.Bar.baz_iff,"∀ n, P n",,,,,,Structural family,2,why,A1,Sparse family,full,Lean source,'
       'Active,Hosted,https://x.test/f.lean,90,,"D1 Zed",Collatz/Foo.lean,D1\n')
CRIT = (Z_HEAD
        + 'D1,bound,implicit,t,s,,,,,,,,,,,full,,,,,,,,,\n'
        + 'P-W9,bound,implicit,Escape energy,"Find blocks on escaping orbits",,,,,,,,,,,escape,Notes,Add,Conditional route,'
          'https://x.test/n,L1,,n-9999999999,,\n')
FAM = "group_key,family,records,prospect,approach,reason,reviewer,criteria\nA1,Sparse family,2,2.5,Use two minima,why,ed,D1 L-aa\n"
RAT = "rank,key,title,mean,median,lean,local,paper,statement,criteria,lean_reason,local_reason,paper_reason\n" \
      "1,S29,One unguarded residue of request 2828,2.7,2.7,2,2,2,Prove a direction,D1 L-aa,lr,lo,pa\n"


class FakeNet:
    def __init__(self, tag="v1"):
        self.tag, self.calls = tag, []
        self.files = {"All-Z.csv": Z, "Criteria.csv": CRIT, "Families.csv": FAM, "Ratings.csv": RAT}

    def __call__(self, url, **kw):
        self.calls.append(url)
        if url == atlas.API:
            base = "https://dl.test/"
            assets = [{"name": n, "size": len(t), "browser_download_url": base + n} for n, t in self.files.items()]
            assets.append({"name": "SHA256SUMS", "size": 1, "browser_download_url": base + "SHA256SUMS"})
            return json.dumps({"tag_name": self.tag, "assets": assets}).encode()
        name = url.rsplit("/", 1)[1]
        if name == "SHA256SUMS":
            return "\n".join(f"{hashlib.sha256(t.encode()).hexdigest()}  {n}" for n, t in self.files.items()).encode()
        return self.files[name].encode()


@pytest.fixture
def synced(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "ext"))
    atlas._CACHE.clear()
    net = FakeNet()
    monkeypatch.setattr(lit, "fetch", net)
    return net


def test_sync_is_atomic_skips_same_tag_and_replaces_old(synced, tmp_path):
    assert atlas.current() is None
    tag, n, changed = atlas.sync()
    assert tag == "v1" and changed and n > 0 and atlas.current()["tag"] == "v1"
    assert atlas.sync()[2] is False and sum(u.endswith(".csv") for u in synced.calls) == 4
    synced.tag = "v2"
    assert atlas.sync()[2] is True and atlas.current()["tag"] == "v2"
    assert [p.name for p in (tmp_path / "ext" / "atlas").iterdir() if p.is_dir()] == ["v2"]


def test_sync_rejects_bad_checksum(synced, monkeypatch):
    orig = FakeNet.__call__

    def tampered(self, url, **kw):
        b = orig(self, url, **kw)
        return b + b"x" if url.endswith("Families.csv") else b
    monkeypatch.setattr(FakeNet, "__call__", tampered)
    with pytest.raises(lit.Unavailable):
        atlas.sync()
    assert atlas.current() is None


def test_records_kinds_links_and_ids(synced):
    atlas.sync()
    recs = {r["id"]: r for r in atlas.records()}
    assert set(recs) == {"atlas:D1", "atlas:L-aa", "atlas:P-W9", "atlas:fam:A1", "atlas:S29"}  # D1 once; escape row kept
    d1 = recs["atlas:D1"]
    assert d1["subkind"] == "estimate" and d1["trust"] == "curated" and not d1["local_only"]
    assert d1["url"] == atlas.SITE + "#record/D1" and d1["status"] == "inferred on paper"
    assert "Quantity: F(X)" in d1["text"] and d1["extra"]["prospect"] == 1.5
    assert {"rel": "refs", "target": "atlas:L-aa"} in d1["links"] and {"rel": "member_of", "target": "atlas:fam:A1"} in d1["links"]
    assert d1["mentions"]["principia"] == ["n-0123456789"] and d1["mentions"]["arxiv"] == ["2111.02635"]
    lean = recs["atlas:L-aa"]
    assert lean["subkind"] == "sufficient-condition" and lean["extra"]["lean_name"] == "Foo.Bar.baz_iff"
    assert {"rel": "part_of", "target": "atlas:D1"} in lean["links"]
    assert all(l["target"] != "atlas:Zed" for l in lean["links"])  # unknown tokens are not links
    assert "escape" in recs["atlas:P-W9"]["tags"] and recs["atlas:P-W9"]["mentions"]["principia"] == ["n-9999999999"]
    assert recs["atlas:fam:A1"]["subkind"] == "family" and recs["atlas:S29"]["subkind"] == "rated-step"
    assert recs["atlas:S29"]["url"].endswith("#score/S29")


def test_search_by_id_phrase_and_unsynced(synced):
    with pytest.raises(lit.Unavailable):
        atlas.search("x", 3, {})
    atlas.sync()
    assert atlas.search("d1", 3, {})[0]["id"] == "atlas:D1"
    top = atlas.search("request 2828", 5, {})
    assert {h["id"] for h in top} >= {"atlas:S29", "atlas:D1"}
    assert atlas.fmt(top[0]).startswith("[atlas] ") and lit.fmt(top[0]).startswith("[atlas] ")


def test_export_policy_metadata_only():
    assert "atlas" in unified_export.TEXT_OK
    att = unified_export.LICENCES["atlas"]["attribution"]
    assert att == atlas.CREDIT and "author's permission" in att and "no licence file yet" in att


def test_registered_as_local_source():
    from principia import litsrc
    s = litsrc.get("atlas")
    assert s.kind == "cache" and s.can_sync and "statement/family" in s.record_kinds
    assert "atlas" in lit.SOURCES and "atlas" in lit.LOCAL_SOURCES
