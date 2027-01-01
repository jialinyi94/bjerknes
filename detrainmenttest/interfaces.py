"""Write the interface blocks that the model generates. Usage: interfaces.py SOURCE_DIR OUTPUT_DIR ROUTINE..."""
import re,sys
P,out=sys.argv[1:3]
for n in sys.argv[3:]:
    L=open(f'{P}/{n}.F90',errors='replace').read().split('\n')
    i=next(k for k,l in enumerate(L) if re.match(r'\s*SUBROUTINE\s',l,re.I)); o=[]; j=i
    def stmt(j):
        r=[L[j]]
        while re.search(r'&\s*(!.*)?$',L[j]):
            j+=1
            r.append(L[j])
        return r,j+1
    r,j=stmt(j); o+=r
    while j<len(L):
        l=L[j]
        if re.match(r'\s*USE\s',l,re.I) or re.match(r'\s*IMPLICIT',l,re.I) or (re.search(r'INTENT\s*\(',l,re.I) and '::' in l and not l.strip().startswith('!')):
            r,j=stmt(j)
            if 'YOMHOOK' not in r[0].upper(): o+=r
        elif l.strip().startswith('#include') or re.match(r'\s*IF\s*\(LHOOK',l): break
        else: j+=1
    o=[x for x in o if x.strip() and not x.strip().startswith('!')]
    open(f'{out}/{n}.intfb.h','w').write('INTERFACE\n'+'\n'.join(o)+f'\nEND SUBROUTINE {n.upper()}\nEND INTERFACE\n')
