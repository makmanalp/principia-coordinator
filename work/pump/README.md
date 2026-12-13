# work/pump: pair-walk pumps on height one (Dingus41, backlog #82)
Stdlib Python, exact integers. Nothing here is Lean-checked. NOTE.md is the text of the findings note.
- walk.py: pair-walk step table, cells, cycle points, centres (self-test: `python3 -I walk.py`).
- finder.py L X: families (p,w,e) with merge or relay exit within L free bits; union mass of pumped cells. Outputs families_L*.tsv, pumped_L*.pkl, find_L*.txt.
- dp.py D: exact first-merge / first-caller-return mass by clock (dp_D30.tsv).
- replay.py: replay of families on real callers (replay_*.txt).  census.py: status of pump cells in work/addrcensus (census_L18.txt).
- instances.py: centre_two, node 87/97 and erichou's shell as pump instances (instances.txt).  inst.py: numerals for instances A-C (inst.txt).
- summary.txt: the table of the note.  delegate_drafts.txt: the Lean-ready statements.
