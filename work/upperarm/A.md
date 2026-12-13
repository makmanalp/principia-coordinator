# A.md -- Pandoro47, backlog #121 upper-arm helpers at V J (scout). Written at about half budget, then frozen.

## Plan
1. probe.py: for every census-closed class at depths 13-17 on rows (2,1)-(2,4) (paid/fork/merged, from
   work/addrcensus/res) and 200 sampled open classes per row and depth 13-20, list the exact contacts of each arm:
   Bottom helpers c with norm(c) or norm(9c-1) equal to the arm label (complete backward enumeration of
   work/vjmap/engine.py, unchanged). Per contact: slope 2^a3^b, offset, Bottom profile, steps j, the step of the
   arm's orbit where the helper joins it, other end, centring in the n-4ce0013262 sense. Re-solve closed classes.
2. analyze.py: frequency of upper vs lower contact by depth, shapes, last hop of the paid path.
3. Mixed radix: since the grammar already contains every Bottom helper below the buyer, a shape-restricted pool
   cannot close more than the census in the same class; the only extra freedom is the radix. vjmix.c (vj2.c with
   class slope 9*2^e*3^k) splits open classes at depth 18-20 into 3^k (k<=4) and 2^t (t<=3) sub-classes.

## First findings
- Computed: re-solve agrees with the census on all 2,028 closed classes processed so far. Every paid class has an
  upper contact (forced: the side-1 component starts at L1 and grows only through helpers at it). 64 of 379 fork
  closures have no upper contact (the fork sits at L1 itself).
- Computed (census flags, all open classes): upper arm bare in 0.885 -> 0.795 of open classes on (2,1) from depth
  13 to 17, 0.64 -> 0.62 on (2,2) (13-15), 0.86 -> 0.81 on (2,3), 0.77 -> 0.76 on (2,4). Lower bare 0.62 -> 0.44 on (2,1).
  So upper contact is not rare in absolute terms (20-40% of open classes have one), but it does not close them.
- Paper (elementary, slopes only): a branch f in {c, 9c-1} that reaches arm label L_h in t forced steps with u odd
  steps has slope(f) = slope(L_h) 2^t/3^u. With 9 | c1 <= S = 9*2^K and arms of slope S, 9S:
  upper 9c-1: u <= o1 and 2^t <= 2^K 3^(u-o1); upper c: u <= o1+2 and 2^t 3^(o1+2-u) <= 2^K;
  lower c: u <= o0 and 2^t 3^(o0-u) <= 2^K;  lower 9c-1: u <= o0-2 and 2^t 3^(o0-2-u) <= 2^K.
  So a helper touching the upper arm must climb at least as steeply as 9B-1 (9c-1 branch) or 9 times more steeply
  (c branch); the lower arm admits helpers 9 times less steep (9c-1 branch). The factor 9 of 9B-1 is the asymmetry.
- Computed: centring in the n-4ce0013262 sense is satisfied by essentially every exact contact (|delta| << 1/2):
  exactness forces c0 ~ c1 a_h/s_h. It does not discriminate here.
- Computed (2 test classes at depth 18): 3^1, 3^2 sub-classes inherit exactly the dyadic contacts, no new ones.

## Provisional verdict
Upper-arm contact happens (20-40% of open classes), mostly through helpers that join the arm's orbit at or near
its label, with no dominant small shape; it closes few classes because the helper's other end must also land on
the lower component. Mixed radix (3^k) adds nothing: I expect the 3^k sub-classes to close at most a few percent
of open depth-18-20 classes beyond what the dyadic step 2^t closes, and the upper-contact share to stay flat under
3-adic splitting. Would count as the opposite outcome: 3^k splitting closing >= 10% of sampled open classes or
raising the upper-contact share by >= 10 points.

## After the reveal (appended at the end of the run)
No work/upperarm/SEALED.md existed, so there was no sealed list to compare with. Against my own provisional verdict
see NOTE.md §2-3: upper contact share 0.23 -> 0.32 of open classes (inside 20-40%), no dominant shape (as expected);
the mixed-radix numbers are in NOTE.md §3. Not predicted: the 91/144 profile is over-represented on the upper arm,
and upper contacts join the arm later in its word than lower contacts (33% at the label vs 21%).
