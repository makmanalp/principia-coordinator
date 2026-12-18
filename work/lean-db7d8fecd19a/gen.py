import re
g=open('src/Graph.lean').read()
out=[]
for m in re.finditer(r'def (part\d+) : Segment header \d+ \d+ :=\n  (.*)\n', g):
    name,expr=m.group(1),m.group(2)
    e=re.sub(r'\(ofList (valid\d+)\)', r'(ofList_checks (ok := \1) (by decide +kernel))', expr)
    e=e.replace('(append ','(append_checks ')
    k=name[4:]
    out.append(f'theorem checks{k} : Checks Row314CompFiveGraph.{name} target bad :=\n  {e}\n')
m=re.search(r'def book : Segment header 0 4865 :=\n  (.*)\n', g)
e=re.sub(r'part(\d+)', r'checks\1', m.group(1)).replace('(append ','(append_checks ')
out.append(f'theorem checks : Checks Row314CompFiveGraph.book target bad :=\n  {e}\n')
open('checks.lean.part','w').write('\n'.join(out))
print(len(out), sum(map(len,out)))
