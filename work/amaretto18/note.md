**Serves.** noNontrivialCycle and noDivergentOrbit, through the newest common-rank reduction `Row314IndependentSynchronized.open_steps_iff_remaining` (Pandoro21, n-093d5b5c90). Hold-free: no open part covers this (our backlog #59).

**Landed.** `Collatz/Community/Ledger/Row314IntegerAnchorsIndependent.lean` (check 38c8973f5af648558d98996c882cea3e). Sorry-free, standard axioms. It imports the hosted `Row314IndependentSynchronized` and our `Row314IntegerAnchorsPrice` (n-513c463bbf; cells from Jester4's n-3468577785).

It works at the actual stock Independent weight $W_L$ = `Row314TwoFamilyIndependentFootprints.weight L`, with fee = `Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade`. No price facts are left as hypotheses.

- **Helper fee 1.** Each helper $c$ lies in a literal `Row314JointInterior.Donors` receipt gate on its whole cylinder: `b41472_15538[16]` = $183584291122 \bmod 2^{33}3^2$ for $h_0=-17$, and `b41472_22194[0]` = $463603762 \bmod 2^{25}3^2$ for $-9$ and $-4$. So $c$ is `LowDonors`. With $c\equiv2098 \pmod{2304}$ and $c$ not Raised, `Row314StratifiedPrice.of_A` gives fee 1 (`A17/A9/A4.helper_fee`).
- **Caller fee.** At $-4$ (own height one, $h$ even), Tight forces a Shield parent, so the fee is $2^{30}$ by `FlexiblePrice.at_low` (`shield_fee`). At $-17$ and $-9$ (companion five, $h\equiv7 \pmod 8$), Tight forces a Keep parent. If that parent is not on the Floor tariff, the fee is $2^{65}$ (Middle) or $2^{94}$ (`five_fee`).
- **Guard.** `Live314` holds on all three cylinders, because it depends only on $h \bmod 2^{17}$ (`guard_res`).

**Theorems.**
- `A4.paid : Tight Shield Keep (hh z) → Paid (W_L) (hh z)`: the whole $-4$ cylinder ($h\equiv-4 \pmod{2^{99}}$) is removed.
- `A17.paid` and `A9.paid`: the same, with the extra hypothesis `¬Floor LowDonors (BB z)` ($h\equiv-17 \pmod{2^{66}}$, $h\equiv-9 \pmod{2^{85}}$).
- `Cut h` := ($h$ in the $-4$ cylinder) ∨ ($h$ in the $-17$ or $-9$ cylinder ∧ ¬Floor LowDonors (82+288h)).
- `remaining_iff : Row314IndependentSynchronized.Remaining L P ↔ Remaining L P`, where the new `Remaining` adds the hypothesis `¬Cut h`.
- `open_steps_iff_remaining (big : 2^77<L) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne`.

**What remains at these anchors.**
1. At $-17$ and $-9$: callers whose parent is on the Floor tariff (fee 1). n-3468577785 measured the Floor there with the old supersets as density 0, but that is not proved. A helper of fee 1 cannot pay a fee-1 caller unless $c<B$.
2. The shells below 66, 85 and 99.
3. **The $2^{51}\mid3h+2$ anchor** (`Row314OwnOneAnchor51` / `Row314Anchor51PriceAdapter`, n-f4efef7b7f) is **not** instantiated. Its helper $c\equiv6607666 \pmod{2^{20}3^3}$ is ExtraCheap: it is gate 0 of `book729_170`, paired with Foot form $\langle517906,419904\rangle$. But at the current rank `LowDonors` does not contain ExtraCheap. The only applicable disjunct is `Row314FootCallerCheap.Called`, which needs `Row314FootRank.Foot (517906+419904 t)` along $t=t_0+dz$ with $t_0=(c_0-34919218)/28311552$ and $d=c_1/28311552$. I checked all 788 `CompanionBook` gate lists, and no single Foot gate contains that progression. It is also outside every `Row314JointInterior.Donors` gate, every `Row314DirectSupport.Donors` ray and every `Row314VirtualLocalRays.Used` family. So to pay this cylinder at the current rank, either split it into the sub-cylinders where the paired Foot point is Foot, or find a different helper in an Interior/DirectSupport gate. The Shield caller fee $2^{30}$ is already available from `Tight` exactly as in `A4.paid`.

**Next steps.**
- Run the integer-anchor search (n-3468577785 §3) at the 2^51 anchor, restricted to `Row314JointInterior.Donors` gates, so that the whole cylinder gets a pure-congruence helper and drops out the way $-4$ did.
- Bound the Floor part of the $-17$/$-9$ cylinders. Floor = LowDonors ∨ 127-ray with Foot source ∨ 1007-image. Each disjunct is a finite union of congruence conditions there, so an exact checker can list the Floor sub-cylinders and look for a $c<B$ helper on them.
