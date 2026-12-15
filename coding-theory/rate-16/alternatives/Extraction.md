# A first-derivative reduction to Spanning at length 32768

Private proof for review. This is a hand argument for the missing extraction step, with a numerical checker. It uses no integral closure of a surface and no curvature or iterated derivation. The only local splitting calculation is an elementary induction on the degree of a polynomial of degree at most five.

Let \(F\) have characteristic 65537, let \(D\) be any \(n=32768\) distinct field elements, and put \(K=2047,\ a=10921\). Let \(f,g\) be arbitrary received words on \(D\). A bad scalar \(z_i\) has a degree-\(\le K\) witness \(P_i\) on at least \(a\) sites where \(f+z_i g=P_i\), such that the two words have no separate degree-\(\le K\) fits on this witnessing set. Choose one witness per distinct bad scalar in an arbitrary finite set.

**Claim.** More than 62513 such scalars force three noncollinear polynomial pairs \((A_j,B_j)\) over \(F\), each of degrees at most \(K\), each with 98 distinct scalars \(z\) for which \(A_j+zB_j\) has at least \(a\) matches to \(f+zg\). Noncollinearity is over \(F(X)\). This is exactly the incidence hypothesis in the definition of Spanning in the accompanying Lean development. Its sufficient theorem then bounds the total by 65544. In particular 65545 bad scalars are impossible. A direct last step appears at the end.

## 1. One interpolation

Use \(w=10920,\ c=24,\ d_*=5\). In variables \(X,Z,Y\) take monomials \(X^u Z^v Y^j\) with \(j\le d_*,\ v+j\le c,\ u+Kj\le w\). Require the polynomial to vanish at each \(X=x,\ Y=f_x+Zg_x\) as a polynomial in \(Z\). The surplus of unknowns over the upper bound on conditions is
\[
       \sum_{j=0}^5(25-j)(10921-2047j)-25n=95.
\]
Thus a nonzero polynomial exists. Its substitution \(Z=z_i,Y=P_i(X)\) is zero since it has degree at most \(w<a\) and at least \(a\) distinct roots.

Factor over an algebraic closure \(k\) of \(F\) and assign every row to one containing irreducible factor. For each such factor \(Q\) let \(d,\delta,W\) denote respectively its \(Y\)-degree, total \((Z,Y)\)-degree, and weighted degree with weights \(1,0,K\). The three degree measures add on products. A factor with \(d=0\) accounts for at most \(\delta\) slopes by testing a nonzero coefficient in \(X\). A factor with \(d=\delta=1\) carrying two rows must be a scalar multiple of \(Y-A-ZB\), since solving at two slopes determines the two coefficients after dividing by the coefficient of \(Y\). They are polynomials over \(F\) of degree at most \(K\), and primitivity discards a common multiplier. Call these factors graphs. A linear factor with just one assigned row is counted separately. Merge repeated graphs.

The work below concerns factors with \(d\ge1,\ \delta\ge2\). We call them nonlinear, including factors linear in \(Y\) with total degree greater than one.

## 2. A single logarithmic derivative

For one nonlinear factor put
\[
 R=\operatorname{Res}_Y(Q,Q_Y),\quad B=\operatorname{rad}(R),\quad
 \mathcal D=B_X\partial_Z-B_Z\partial_X .
\]
The radical here is the product of distinct irreducible factors in \(k[X,Z]\), taken as 1 for a constant. The resultant is nonzero by irreducibility, primitivity and \(d<65537\). It satisfies
\[
 \deg_X R\le U=(2d-1)W-Kd^2,\qquad
 \deg_Z R\le V=(2d-1)\delta .
\]
Indeed every term in the determinant contains \(2d-1\) coefficients with original \(Y\)-indices summing to \(d^2\). The latter follows by scaling \(Y\) by an indeterminate in both arguments of the resultant and including the factor from differentiation. A coefficient of index \(j\) costs at most \(W-Kj\) in \(X\).

Discard at most \(V\) assigned slopes on which \(R(X,z_i)\) is identically zero. On each remaining row define
\[
                 T_i=-Q_Z(X,z_i,P_i)/Q_Y(X,z_i,P_i).
\]
For this factor choose a common \(\tau\in k\) avoiding all sites and the roots of the finitely many surviving row separants \(Q_Y(X,z_i,P_i)\). Pass to \(t=1/(X-\tau)\), changing \(Q\) to \(t^W Q(\tau+1/t,Z,Y/t^K)\), messages to \(t^K P_i(\tau+1/t)\), and both received values at each site by the site multiplier \(t^K\). These transformations preserve weighted caps and matches. Irreducibility follows by localization, since exact weight precludes a factor \(t\). The transformed \(T_i\) is \(t^K T_i(\tau+1/t)\), so has pole order at infinity at most \(K\). Rename \(t\) to \(X\) and recompute \(R,B,\mathcal D\) in this chart. No surviving specialization of \(R\) becomes identically zero, since the substitution is invertible over the field of rational functions. In particular the leading coefficient in \(Y\) stays nonzero on each such slope. The same \(U,V\) remain upper bounds.

We will need just this polynomial identity. Write \(y_1,\ldots,y_d\) for the distinct roots of \(Q\) over a splitting field of \(k(X,Z)\). The derivation \(\mathcal D\) extends uniquely by implicit differentiation of separable equations. For a constant \(\lambda\in k\) set \(A=Q(X,Z,\lambda)\) and \(H_j=A/(y_j-\lambda)\). Here \(A\ne0\) by irreducibility and \(\delta\ge2\). Then
\[
      \chi(S,s)=\prod_{j=1}^d(S-H_j-s\mathcal D H_j)
                    \quad\text{belongs to }k[X,Z,S,s].                 \tag{1}
\]
In particular, the polynomial with \(s=0\) is
\[
              \chi(S,0)=S^d Q(X,Z,\lambda+A/S)/A .                     \tag{2}
\]
The right side is monic and polynomial by the binomial theorem. Also \(H_j\) is polynomial in \(y_j\) with base-polynomial coefficients, by subtracting the equation at \(\lambda\) from that at \(y_j\).

### Elementary verification of (1)

Symmetry gives rational coefficients in \(X,Z\). We rule out each possible irreducible denominator \(\pi(X,Z)\) by power series at its generic zero. At least one of \(\pi_X,\pi_Z\) is nonzero since \(k\) is perfect. If \(\pi_X\ne0\) take a root \(\xi\) of \(\pi(X,Z)\) over \(k(Z)\) and set \(X=\xi+u\), with coefficient field the separable closure of \(k(Z)\). The root is simple. Thus the order of a substituted rational function in \(u\) is exactly its order at \(\pi\), by polynomial division over \(k(Z)\). Interchange \(X,Z\) as needed. The coefficient-field derivative exists on this separable closure by implicit differentiation.

For \(\pi\nmid R\) the leading coefficient and resultant are units. All \(y_j\) have ordinary power series expansions, since the distinct constant roots lift one coefficient at a time. The derivation in these coordinates is a sum of the coefficient-field derivative and the \(u\)-derivative with power-series multipliers, so it preserves ordinary power series. Thus no denominator occurs.

For \(\pi\mid R\) the product rule gives \(\pi\mid\mathcal D\pi\), so \(\mathcal Du\) is divisible by \(u\), since \(\pi\) is \(u\) times a unit. The derivation now preserves power series in \(u^{1/e}\) for any \(e\) prime to the characteristic, by setting \(\mathcal D(u^{1/e})=u^{1/e}\mathcal Du/(eu)\).

For completeness, (2) splits in such series. More generally take any monic polynomial over the indicated power series ring of degree \(h\le5\). All its constant roots are in the coefficient field since \(h\) is below the characteristic. Relatively prime monic factors of the reduction lift by solving for the two coefficient corrections at successive orders. At each order the map on corrections of degrees below the factor degrees sends \((a,b)\) to \(a g+b f\) for the two reduced factors \(f,g\). It is injective by coprimality and bijective by dimension. Thus when there are two distinct reduced roots one can induct on the degree. Otherwise translate to eliminate the degree-\((h-1)\) coefficient by division by \(h\). The reduction is then \(S^h\). If any lower coefficient \(a_j\) is nonzero, take
\[
                  \beta=\min_{j<h,\ a_j\ne0}\frac{\operatorname{ord}_u a_j}{h-j}.
\]
Substitute \(S=u^\beta L\) and divide by \(u^{h\beta}\), adjoining a root of \(u\) of order at most \(h\). Now the reduction has a nonzero lower coefficient and still no degree-\((h-1)\) coefficient, so cannot be a single repeated root. Factor and induct. If there is no lower coefficient, splitting is immediate. Repeating gives denominators with all prime factors at most five.

Consequently both \(H_j\) and \(\mathcal D H_j\) have no negative exponents at \(\pi\), proving (1). In particular for a surviving row \(i\) the rational function \((\mathcal D H)_i\) is a polynomial in \(X\). Indeed the leading coefficient in \(s\) of \(\chi(sS,s)\) gives a monic polynomial for it after specialization. The specialization is legitimate since \(H\) is polynomial in \(y\) and its derivative uses at most the denominator \(Q_Y\), nonzero on that row. A rational root of a monic polynomial over \(k[X]\) has constant reduced denominator.

## 3. Finite pole count

At a finite \(x\) let \(c_i(x)\) be the minimum order at \(x\) of the coefficients in \(Y\) of \(Q(X,z_i,Y)\). Choose \(\lambda\) with \(\operatorname{ord}_x A(X,z_i)=c_i(x)\) and \(\lambda\ne P_i(x)\), avoiding finitely many values. Then \(H_i=A(X,z_i)/(P_i-\lambda)\) has order \(c_i(x)\). Differentiate \((y-\lambda)H=A\) once. Since \((\mathcal D H)_i\) is polynomial, \((\mathcal D y)_i\) has pole order at most \(c_i(x)\). Moreover
\[
            (\mathcal D y)_i=B_X(X,z_i)T_i-B_Z(X,z_i)P_i'.
\]
The other denominator bound \(Q_Y(X,z_i,P_i)\mid R(X,z_i)\) follows from the resultant identity. Thus the pole order of \(T_i\) at \(x\) is at most
\[
 c_i(x)+\gamma_i(x),\qquad
 \gamma_i(x)=\min\{\operatorname{ord}_x R(X,z_i),
                         \operatorname{ord}_x B_X(X,z_i)\}.
\]
Use infinite order for a zero polynomial.

Over the distinct assigned slopes,
\[
                  \sum_{i,x}c_i(x)\le2W\delta,\qquad
                  \sum_{i,x}\gamma_i(x)\le2UV .                        \tag{3}
\]
For the first inequality take two coprime constant linear combinations of the coefficients of \(Q\) in \(Y\) and form their \(X\)-resultant. Choose the first nonzero on every surviving slope, then choose the second also avoiding each irreducible factor of the first. This is possible over infinite \(k\) by primitivity. For the second remove the \(Z\)-only factors from \(R\). Each remaining irreducible factor occurs once in \(B\), and has nonzero \(X\)-derivative since its \(X\)-degree is at most \(U\le47105<65537\). The remainder is therefore coprime to \(B_X\), and its specialization has the same \(X\)-root orders as \(R\) on surviving slopes. If the remainder is constant all \(\gamma_i(x)\) vanish. Otherwise take the \(X\)-resultant with \(B_X\).

In both uses the order of the resultant at the slope is at least the degree of the specialized gcd. The specialized Sylvester image consists of polynomials divisible by that gcd in the ambient polynomial space with the original degree bound. Its codimension is at least the gcd degree. Constant row operations now give at least this order of vanishing of the determinant. This works also with a degree drop or one identically zero specialization. If both input degrees in \(X\) are zero there is no finite root to count. The two bidegree bounds give (3).

## 4. A first-order site test

At a site \(x\) put \(l=f_x+Zg_x\) in the chosen chart. Write
\[
                    Q(x,Z,Y)=(Y-l)^j M(Z,Y),\qquad M(Z,l)\ne0 .
\]
Such a factorization exists as \(Q\) is not divisible by \(X-x\). Discard at this site at most \(\delta\) slopes annihilating \(M(Z,l)\). If \(j=0\) there are no remaining matches. If \(j=1\), implicit differentiation directly gives \(T_i(x)=g_x\) at a remaining match.

Suppose \(j\ge2\). Then \(X-x\mid R\), so \(B_X(x,Z)\ne0\) and \(B_Z(x,Z)=0\). Discard at most \(V\) further slopes annihilating \(B_X(x,Z)\). At any remaining match \(Y=P_i(x)=l(z_i)\), choose \(\lambda\ne l(z_i)\) with \(A(x,z_i)\ne0\), possible since \(M(z_i,l(z_i))\ne0\). By Section 3, \(T_i\) is regular there. Define
\[
                     h(Z)=\frac{A(x,Z)}{l(Z)-\lambda}.
\]
We have the following divisibility in \(k(Z)[S,s]\):
\[
             (S-h-s B_X(x,Z)h')^j\mid \chi(S,s)(x,Z).                 \tag{4}
\]
Indeed in Section 2 use \(u=X-x\). Precisely \(j\) roots of (2), counted with multiplicity, have constant term \(h\), as follows from (2) by the invertible change of variable at this nonzero root. For each of these the constant term of \(\mathcal D H\) is \(B_X(x,Z)h'\), since \(\mathcal D u\) is divisible by \(u\). This proves (4).

Division by the displayed monic power in \(S\) involves only coefficients regular at \(z_i\), so (4) specializes there. At \(s=0\) its factor has exactly multiplicity \(j\), again by (2) and \(M(z_i,l(z_i))\ne0\). At the match the row supplies the root \(S=h(z_i)+s(\mathcal D H)_i(x)\). The quotient in (4) is nonzero at \(s=0,S=h(z_i)\), so this root must satisfy the linear factor. Thus
\[
                (\mathcal D H)_i(x)=B_X(x,z_i)h'(z_i).
\]
Differentiate \((y-\lambda)H=A\) once and compare at the site with \((l-\lambda)h=A(x,Z)\) differentiated in \(Z\). Because \(B_Z(x,Z)=0\), \(B_X(x,z_i)\ne0\) and \(h(z_i)\ne0\), this gives \(T_i(x)=g_x\). At most \(V+\delta\) scalar matches per site were lost.

## 5. Combining the factors

The sums of \(U,V\) over the nonlinear factors are at most \(47105,216\) respectively. For \(U\), combining two triples of degrees only increases the bound, since \(W_i\ge Kd_i\) implies
\[
     2d_1 W_2+2d_2 W_1-2Kd_1d_2\ge0.
\]
Enlarge the resulting weight to \(w\), then increase degree to 5, noting \(w\ge5K\). This gives \(9w-25K=47105\). The \(V\) bound is \(9c=216\). Thus at most 216 rows were globally discarded, and (3) gives the aggregate finite pole allowance
\[
           E=2wc+2\cdot47105\cdot216=20873520 .
\]
Use the slightly loose site-loss allowance \(L=216+2c=264\).

For the \(s\) surviving nonlinear rows, undo the chart changes and retain those scalar matches where the derivative equals the received second entry. In original coordinates \(T_i\) has a denominator of degree at most \(e_i\) and numerator of degree at most \(K+e_i\), where \(e_i\) is its finite pole sum in the new chart. Indeed its pole order at infinity in that chart is at most \(K\). Undo the change by multiplying by \((X-\tau)^K\) and substituting \(1/(X-\tau)\), then clear \((X-\tau)^{e_i}\). The retained matches are regular, and \(\sum e_i\le E\).

For fixed row \(i\), at a retained match for \(i\) and any scalar match for \(j\) we have
\[
                      P_i+(z_j-z_i)T_i-P_j=0 .
\]
After clearing the denominator this has degree at most \(K+e_i\). There are at most \(c\) indices \(j\) making it an identity, since each such \(z_j\) is a root over \(k(X)\) of the corresponding original factor evaluated at \(Y=P_i+(Z-z_i)T_i\). That polynomial in \(Z\) is nonzero by irreducibility and total degree at least two, and the total degrees sum to at most \(c\).

Let \(m_x,h_x\) count scalar and retained matches on the surviving rows. Then \(h_x\ge m_x-L\), and \(\sum m_x\ge as\). Consequently
\[
       a^2s^2/n-asL \ \le\ \sum_x m_x h_x
                      \ \le\ Ks^2+s[E+(n-K)c].
\]
The lower bound is trivial if \(as/n\le L\), and otherwise follows from convexity of \(m(m-L)\). The upper bound counts the ordered comparisons just proved. Hence
\[
 s\le\left\lfloor\frac{n(aL+E+(n-K)c)}{a^2-nK}\right\rfloor=15378 .
\]
Including the 216 discarded slopes and at most \(c\) vertical or singleton exceptions, at most **15618** rows are outside graph assignments.

## 6. Elementary incidence finish

At most five graphs occur. Call a graph rich if assigned at least 98 distinct slopes. All other graph assignments cost at most \(5\cdot97=485\). A graph with \(t\) joint sites and \(h\) assigned slopes satisfies
\[
              h\max(1,a-t)\le n-t,\qquad h\le n-a+1=21848.
\]
Indeed every badness witness needs a match outside the graph's joint sites. Each outside site supports at most one matching scalar on that graph. Thus a rich graph has \(t\ge10696\).

With at most two rich graphs the count is at most \(15618+485+2\cdot21848<65544\). If all rich graph points are collinear in the plane over \(F(X)\), let \(H_0\) count sites outside the union of their joint sets. At each site in the union, all nonzero mismatch vectors are proportional by evaluating the collinearity determinants and using a joint graph as origin. Thus the \(b\) rich graphs together contribute at most \(n+(b-1)H_0\). Any two joint sets intersect in at most \(K\) sites by subtraction of an unequal entry. For three graphs \(H_0\le n-3\cdot10696+3K=6821\), and for four or five use four graphs to get \(H_0\le n-4\cdot10696+6K=2266\). The total in all these cases is at most
\[
             15618+485+\max(43696,32768+13642,32768+9064)
                      =62513 .
\]
More rows force three noncollinear rich graph pairs. Selecting 98 of the assigned scalars for each pair gives Spanning.

For completeness, for such a triple the nonzero determinant of their rows \((1,A_i,B_i)\) has degree at most \(2K\). At a site belonging to \(j\ge1\) joint sets, subtracting a joint row from the others shows order at least \(j-1\). The joint union therefore has size at least \(3\cdot10696-2K=27994\). A message on none of these three graphs at its slope can match on at most
\[
                 n-27994+3K=10915<10921
\]
sites, by polynomial subtraction on each joint set. All rows must be on one of the three graphs, giving at most \(3\cdot21848=65544\). This proves the claimed unconditional upper bound for the field of order \(65537^9\) and indeed any field of characteristic 65537.

The arithmetic in this note is checked in [check.py](check.py). The logarithmic derivation is adapted from the private Triple manuscript. The one-sided incidence count is from the earlier private Slopes draft. This proof does not supply a Lean formalization of the extraction step.
