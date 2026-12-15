"""Extended catalogue of affine comparisons P(a n + b) <-> P(c n + d)  (stdlib, exact integers).
Run: python3 -I build.py   -> comparisons.tsv.   Sources are hand-curated from work/equiv-catalogue/CATALOGUE.md
(note n-0d64d9786b), anton's n-90f18669db and the steer; every computed column is recomputed here."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import *

# id, f=(a,b), g=(c,d), direction (f->g, f<->g), domain note, source, status of "implies Collatz"
# status: lean-iff (landed collatz_iff), paper, chain (through the rank reduction, Lean), free, unknown, example
R = []
def row(i, f, g, dr, dom, src, st): R.append((i, f, g, dr, dom, src, st))
row('crest_link', (1,1), (9,11), '->', 'y=n+1>0', 'TowerJumpIsCollatz.collatz_iff_crest_link (erichou)', 'lean-iff')
row('tower_jump', (4,4), (12,14), '->', 'crest c=4n+5', 'TowerJumpIsCollatz.collatz_iff_tower_jump', 'lean-iff')
row('crest_mod3', (3,2), (27,20), '->', 'y=2 mod 3', 'TowerJumpMod3.collatz_iff_crest_link_mod3 (mali)', 'lean-iff')
row('crest_1_mod24', (24,24), (72,74), '->', 'c=1 mod 24, c>1', 'CrestClassSuffices.collatz_iff_crest_1_mod_24 (vadymshvydun)', 'lean-iff')
row('crest_9_mod24', (24,8), (72,26), '->', 'c=9 mod 24', 'CrestClassSuffices.collatz_iff_crest_9_mod_24', 'lean-iff')
row('crest_17_mod24', (24,16), (72,50), '->', 'c=17 mod 24', 'CrestClassSuffices.collatz_iff_crest_17_mod_24', 'lean-iff')
row('crest_41_mod48', (48,40), (144,122), '->', 'c=41 mod 48', 'CrestClassSuffices.collatz_iff_crest_41_mod_48', 'lean-iff')
row('crest_1_mod16', (1,1), (27,29), '->', 's=n+1>0', 'CrestClassThin.collatz_iff_crest_1_mod_16 (michaelcole)', 'lean-iff')
for e, who in ((1,'CrestMulPow.collatz_iff_mul_three (deusalter)'), (2,'CrestClassThin.collatz_iff_mul_nine'),
               (3,'CrestClassThin.collatz_iff_mul_twenty_seven'), (4,'CrestClassThinFour (ryanflynn)'), (5,'CrestClassThinFive (ryanflynn)')):
    row('mulpow_%d' % e, (2,1), (2*3**e, 3**e), '->', 'u odd', who, 'lean-iff')
for G, who in ((1,'DeepTowerJumpOne.collatz_iff_level_one (matthewhart)'), (2,'DeepTowerJumpTwo.collatz_iff_level_two'),
               (3,'TowerJumpLevelThree.collatz_iff_level (pragyaangaur)'), (4,'TowerJumpLevelFour.collatz_iff_level')):
    rho = 3 if G % 2 else 1
    row('level_%d' % G, (4*3**G, rho*3**G - 1), (12*3**G, 3*rho*3**G - 1), '->', 'crest c=3^%d(4n+%d)' % (G, rho), who, 'lean-iff')
row('nine_progression', (9,2), (81,20), '->', 't>=0', 'DeepTowerJumpTwo.collatz_iff_nine_progression', 'lean-iff')
row('append_one', (4,3), (8,7), '->', 'u=n+1', 'DeepTowerJumpTwo.collatz_iff_append_one', 'lean-iff')
row('append_one_16', (16,15), (32,31), '->', 'u=n+1', 'TowerJumpLevelFour.collatz_iff_binary', 'lean-iff')
row('adjacent_6_mod_8', (8,6), (8,7), '->', 'x=6 mod 8', 'TowerJumpAdjacent.collatz_iff_adjacent_six_mod_eight (DreamingOfClouds)', 'lean-iff')
row('successor_72', (72,16), (72,17), '->', 't>=0', 'ConsecutiveTowerWindow.collatz_iff_successor (desenyon)', 'lean-iff')
row('bottom_link', (2,3), (4,7), '->', 'odd b>=3', 'ThreeRowsUnfundedIsCollatz.collatz_iff_bottom_link (erichou)', 'lean-iff')
row('odd_w_27w+2', (2,1), (54,29), '->', 'w odd', 'n-2fa50d21bb (anton), audit n-012143bd77; no Lean iff', 'paper')
for g in (0, 1, 2):
    row('ternary_tower_g%d' % g, (3**g, 3**g - 1), (3**(g+2), 3**(g+2) - 1), '->', 'w=n+1', 'TernaryTowerG%d.collatz_iff_ternary (pragyaangaur)' % g, 'lean-iff')
    row('ternary_back_g%d' % g, (3**(g+3), 3**(g+3) - 1), (3**(g+1), 3**(g+1) - 1), '->', 'u=n+1', 'TernaryBackG%d.collatz_iff_ternary' % g, 'lean-iff')
row('eight_plus_seven', (1,1), (8,15), '->', 'x=n+1', 'Row314EightPlusSevenCriterion.goals_iff (kolpakovalexander)', 'lean-iff')
row('eight_plus_seven_9', (9,9), (72,79), '->', '9 | x', 'Row314NineCallerDescent.goals_iff', 'lean-iff')
row('odd_progression', (18,15), (1458,1245), '<->', 'i>=0', 'Row314OddProgression.single_iff (anton)', 'lean-iff')
row('binary_gap_6', (4,3), (256,255), '<->', 'u=n+1', 'FixedBinaryGapSigned.collatz_iff_binary_six (desenyon)', 'lean-iff')
row('profile214', (144,10), (1296,89), '<->', 'k>=0', 'OneFamilyReduction.collatz_iff_profile214 (erichou)', 'lean-iff')
row('anton_2021_2024', (19683,2021), (19683,2024), '<->', 'n>=0', 'PowerOneTwentyEighthRank.normalized_iff, n-90f18669db (anton)', 'lean-iff')
row('anton_consecutive', (294912,30279), (294912,30280), '<->', 'm=30279 mod 294912', 'steer a274960f (anton): 15 forced steps to the row above (Computed; draft D2)', 'paper')
row('Q_all_callers', (9,1), (81,8), '<->', 'b=1 mod 9 (all; the open set is Live b only)', 'Row314Ray40ThreeGates.open_steps_iff (rank form: Q at Live callers)', 'chain')
row('free_4_mod_8', (8,4), (8,5), '<->', 'm=4 mod 8', 'orbit identity T^3', 'free')
row('free_2_mod_16', (16,2), (16,3), '<->', 'm=2 mod 16', 'orbit identity T^4', 'free')
row('free_n_4n+1', (2,1), (8,5), '<->', 'n odd', 'orbit identity T(n)=T^3(4n+1) (classical; Cadogan-type)', 'free')
row('cadogan_as_quoted', (16,13), (3,4), '<->', 'k>=0', 'work/lit-nullset memo quotes "16k+13 vs 3k+4" (paper not re-read)', 'unknown')
row('adjacent_all', (1,1), (1,2), '<->', 'all m>0', 'generator; contains the crest_link family (index 0 mod 8)', 'paper')
row('adjacent_8_mod_16', (16,8), (16,9), '->', 'm=8 mod 16 (crest link at odd y)', 'no source found', 'unknown')
row('adjacent_m1_mod_32', (32,31), (32,32), '<->', 'm=-1 mod 32: (x, 243x-1)', 'ladder rung, cf. control 9', 'unknown')
row('shift_2', (1,1), (1,3), '<->', 'all n', 'example: shift 2', 'example')
row('times_5', (1,1), (5,5), '<->', 'all n', 'example: a/c not in <2,3>', 'example')

def changes(w, f, g, N, scale):
    cnt, first, tot = 0, '', 0
    for n in range(N):
        x, y = f[0]*n + f[1]*scale, g[0]*n + g[1]*scale
        if x <= 0 or y <= 0: continue
        tot += 1
        if w.P(x) != w.P(y):
            cnt += 1
            if first == '': first = str(n)
    return '%d/%d@%s' % (cnt, tot, first or '-')

def main(N=1500):
    w5, wm, pl = World(5), World(-1), World(1, avoid=341)
    hdr = ['id', 'f', 'g', 'direction', 'domain', 'source', 'derivation', 'implies_collatz', 'commensurable',
           'type_k', 'type_e', 'base_y', 'adj_lift', 'free_frac_depth10', 'generated_by',
           'w5_scaled_changes', 'w-1_scaled_changes', 'w5_literal_changes', 'planted341_changes']
    out = ['\t'.join(hdr)]
    for (i, f, g, dr, dom, src, st) in R:
        t = ctype(f, g)
        comm = t is not None
        ff = free_fraction(f, g, 10)
        lift = adj_lift(f, g)
        # exact check of the lift on n = 0..40
        ls = ''
        if lift:
            A, B = lift['m']
            for n in range(41):
                m = A*n + B
                xs, ys = m, m + 1
                for _ in range(lift['i_first']): xs = T(xs)
                for _ in range(lift['i_second']): ys = T(ys)
                fx, gx = f[0]*n + f[1], g[0]*n + g[1]
                assert {xs, ys} == {fx, gx}, (i, n)
            ls = 'm=%d mod %d; T^%d(m),T^%d(m+1)' % (B % A if A else B, A, lift['i_first'], lift['i_second'])
        if i == 'anton_2021_2024':
            for n in range(41):
                m = 30279 + 294912*n; a, b = m, m + 1
                for _ in range(15): a, b = T(a), T(b)
                assert (a, b) == (2021 + 19683*n, 2024 + 19683*n)
            ls = 'm=30279 mod 294912; T^15(m),T^15(m+1) (uses odd back-steps)'
        if st == 'free' or ff == 1:
            deriv, imp = 'orbit identity (Computed: forced merge on every class)', 'no (vacuous: holds for every invariant P)'
        elif st == 'lean-iff':
            deriv, imp = 'Lean (iff landed); hypothesis itself open', 'yes' + (' (one direction suffices: ' + dr + ')' if dr == '->' else ' (two-way statement)')
        elif st == 'chain':
            deriv, imp = 'Lean (rank reduction chain)', 'yes (two-way; needs it only at Live callers)'
        elif st == 'paper':
            deriv, imp = 'Paper + Computed', 'yes on paper' + (' (one direction)' if dr == '->' else ' (two-way statement)')
        else:
            deriv, imp = 'Computed here', 'unknown (true if Collatz; no certificate known)'
        if comm:
            k, e, mu, rho, sw = t
            gen = 'Adj -> type C(%d,%s) by forced steps' % (k, e) + ('' if e.denominator == 1 and (k == 0 or e % 3) else ' (enters Adj types after one more odd step)')
            tk, te, by = str(k), str(e), '%d n + %d' % (mu, rho)
        else:
            gen, tk, te, by = 'not generated by orbit identities (a/c not 2^u 3^v)', '', '', ''
        out.append('\t'.join([i, '%d n + %d' % f, '%d n + %d' % g, dr, dom, src, deriv, imp, 'yes' if comm else 'no',
                              tk, te, by, ls, '%.4f' % float(ff), gen,
                              changes(w5, f, g, N, 5), changes(wm, f, g, N, -1), changes(w5, f, g, N, 1), changes(pl, f, g, N, 1)]))
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'comparisons.tsv'), 'w').write('\n'.join(out) + '\n')
    print(len(R), 'rows written')

if __name__ == '__main__':
    main()
