# A finite-matrix and first-derivative reduction to Spanning at length 32768

Private proof for review. This is a hand argument for the missing extraction step, with a numerical checker. It uses no integral closure of a surface and no curvature or iterated derivation. The local calculation uses multiplication matrices of size at most five, the trace pairing, and elementary operations on polynomials.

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

We use the following polynomial identity. Write \(y_1,\ldots,y_d\) for the distinct roots of \(Q\) over a splitting field of \(k(X,Z)\). The derivation \(\mathcal D\) extends uniquely by implicit differentiation of separable equations. For a constant \(\lambda\in k\) set \(A=Q(X,Z,\lambda)\) and \(H_j=A/(y_j-\lambda)\). Here \(A\ne0\) by irreducibility and \(\delta\ge2\). Then
\[
      \chi(S,s)=\prod_{j=1}^d(S-H_j-s\mathcal D H_j)
                    \quad\text{belongs to }k[X,Z,S,s].                 \tag{1}
\]
In particular, the polynomial with \(s=0\) is
\[
              \chi(S,0)=S^d Q(X,Z,\lambda+A/S)/A .                     \tag{2}
\]
The right side is monic and polynomial by the binomial theorem. Also \(H_j\) is polynomial in \(y_j\) with base-polynomial coefficients, by subtracting the equation at \(\lambda\) from that at \(y_j\).

Let \(E=k(X,Z)\), \(L=E[y]\) for a root of the nonlinear factor \(Q\). This is a separable field extension of degree \(d\le5\). Represent each element of \(L\) by its \(d\times d\) multiplication matrix over \(E\). Here \(H=A/(y-\lambda)\). We apply derivations to field elements before taking multiplication matrices. The norm of \(S-H-s\mathcal D H\) is (1).

### A matrix order

For an irreducible polynomial \(\pi\in k[X,Z]\), let \(v\) denote the exponent of \(\pi\) in a rational function. Its local ring \(R_\pi=\{a:v(a)\ge0\}\) is a discrete valuation ring, directly by unique factorization. For a matrix \(u\) with characteristic polynomial \(T^d+\sum_{j=1}^d c_jT^{d-j}\), put
\[
                  \omega(u)=\min_{1\le j\le d}v(c_j)/j,\qquad v(0)=+\infty .
\]
For nonzero field elements this is finite since the determinant is nonzero. For commuting matrices,
\[
 \begin{split}
       \omega(u+v_0)&\ge\min(\omega(u),\omega(v_0)),\\
       \omega(uv_0)&\ge \omega(u)+\omega(v_0),\\
       \omega(au)&=v(a)+\omega(u)\qquad(a\in E^\times).
 \end{split}                                                        \tag{2a}
\]
For a zero field element the order is infinite. In the addition inequality if both orders are infinite, commuting nilpotents have nilpotent sum. The product inequality also holds if a commuting factor is nilpotent. Here are details of the elementary rescaling used to see these facts.

Put \(M=d!\). If needed to make the orders integral, use the formal scalar \(t\) with \(t^M=\pi\). The ring \(E[t]/(t^M-\pi)\) is a field by Eisenstein, and
\[
  \nu\left(\sum_{i=0}^{M-1} a_i t^i\right)=
                \min_i(v(a_i)+i/M)
\]
is an order function by direct multiplication, since the least term is unique in each factor. Its nonnegative ring is again a discrete valuation ring with uniformizer \(t\) and the same residue field. This construction is used only for scalar multiplication of matrices.

Matrices with nonnegative \(\omega\) have all their characteristic coefficients in the local ring. Any finite commuting collection of these matrices can simultaneously be put over the local ring by changing basis. Indeed take the lattice generated from the standard basis by all products of powers of these matrices, each exponent between zero and \(d-1\). Cayley–Hamilton makes it stable, and it is free of rank \(d\) by the elementary module theorem over a principal ideal domain. Hence sums and products have nonnegative \(\omega\). Rescale the two matrices by powers of \(t\) to obtain (2a), using a common scaling by the lesser order for addition and individual scalings for multiplication. A matrix with nonnegative \(\omega\) has positive \(\omega\) exactly when its reduction in a stable basis is nilpotent. It has inverse of nonnegative \(\omega\) if its reduced determinant is nonzero. Consequently multiplication by such an invertible commuting matrix preserves \(\omega\), by (2a) in both directions. The order of a sum of two commuting matrices of unequal orders equals the lesser by subtraction.

### A derivation lemma

Suppose \(\pi\mid\mathcal D\pi\), so \(v(\mathcal D a)\ge v(a)\) on \(E\) by the product rule. We prove
\[
                     \omega(\mathcal D u)\ge \omega(u)\quad (u\in L).          \tag{2b}
\]
No derivation will be applied to the rescaling variable \(t\).

The losses \(\omega(u)-\omega(\mathcal D u)\) for nonzero \(u,\mathcal D u\) are bounded above. In a fixed basis \(b_j\) of \(L/E\) use the trace-dual basis \(b_j^*\) supplied by separability. The coordinate \(a_j=\operatorname{Tr}(b_j^*u)\) satisfies
\[
        v(a_j)\ge \omega(b_j^*u)\ge \omega(b_j^*)+\omega(u)
\]
by the first characteristic coefficient and (2a). Apply the product rule to \(u=\sum a_j b_j\) and use (2a). This gives the asserted bound depending only on the two bases and the derivatives of the \(b_j\).

If a positive loss occurred, there would be a positive maximum because orders lie in \(\frac1M\mathbb Z\). Choose \(u\) attaining it, put \(r=M\omega(u)\in\mathbb Z\), and write
\[
                A_0=\pi^{-r}u^M,\qquad U=t^{-r}u .
\]
The latter is just a rescaled matrix of order zero. We have \(A_0=U^M\), so \(A_0\in L\) has nonnegative order and a nonnilpotent reduction. Take a polynomial \(G\) with coefficients in \(R_\pi\) lifting the monic polynomial whose roots are the distinct nonzero eigenvalues of the reduction of \(A_0\), each once. This polynomial is defined over the residue field since every factor of a degree-\(d\) polynomial is separable when irreducible, as the residue characteristic exceeds \(d\). In particular \(G(0)\) is a unit.

Now put \(b=uG(A_0)\). In a stable basis for \(U\), every eigenvalue \(\lambda\) of its reduction satisfies
\[
                      \lambda \bar G(\lambda^M)=0 .
\]
Thus \(t^{-r}b=UG(U^M)\) has nilpotent reduction and \(\omega(b)>\omega(u)\). Conversely the matrix
\[
                         J=G(A_0)+M A_0G'(A_0)
\]
has invertible reduction. At a zero eigenvalue of \(A_0\) its value is \(\bar G(0)\ne0\), and at a nonzero eigenvalue \(v_0\) it is \(M v_0\bar G'(v_0)\ne0\), using \(65537\nmid M\).

Differentiate the identity for \(b\) in \(L\), writing \(\mathcal D_{\rm coeff}\) for coefficient differentiation of \(G\). The result is
\[
 \mathcal D b
   =J\mathcal D u+
     u\left((\mathcal D_{\rm coeff}G)(A_0)
         -r\frac{\mathcal D\pi}{\pi}A_0G'(A_0)\right).
\]
The second term has order at least \(\omega(u)\). The first has order \(\omega(\mathcal D u)<\omega(u)\). Hence \(\mathcal D b\ne0\) and \(\omega(\mathcal D b)=\omega(\mathcal D u)\). In particular \(b\ne0\), and its loss is strictly larger than the maximum. This contradiction proves (2b).

### Polynomiality of the derivative identity

At any \(\pi\mid R=\operatorname{Res}_Y(Q,Q_Y)\), the choice \(B=\operatorname{rad}(R)\) gives \(\pi\mid\mathcal D\pi\). Equation (2) gives \(\omega(H)\ge0\) by its characteristic polynomial. By (2b) also \(\omega(\mathcal D H)\ge0\). A common stable basis shows the determinant (1) has coefficients in \(R_\pi\).

When \(\pi\nmid R\), the leading coefficient of \(Q\) in \(Y\) is a unit, and \(y\) has an integral multiplication matrix in the power basis. The resultant identity makes \(Q_Y(y)\) invertible there over \(R_\pi\). Thus \(\mathcal D y\), and then \(H,\mathcal D H\), also have matrices over the local ring. No prime can occur in the denominator of any coefficient of (1), which proves polynomiality.

In particular for a surviving row \(i\) the rational function \((\mathcal D H)_i\) is a polynomial in \(X\). Indeed the leading coefficient in \(s\) of \(\chi(sS,s)\) gives a monic polynomial for it after specialization. The specialization is legitimate since \(H\) is polynomial in \(y\) and its derivative uses at most the denominator \(Q_Y\), nonzero on that row. A rational root of a monic polynomial over \(k[X]\) has constant reduced denominator.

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
For \(\pi=X-x\) at the multiple matched line, put \(H,\mathcal D H\) over the local ring in a common stable basis, and triangularize their commuting reductions over an algebraic closure of the residue field \(k(Z)\). Equation (2) shows that exactly \(j\) diagonal entries of the reduced \(H\) equal \(h=A(x,Z)/(l-\lambda)\). Let \(P\in R_\pi[T]\) lift the squarefree part of that reduced characteristic polynomial, now including a zero root if present. The reduction of \(P(H)\) is nilpotent, so \(\omega(P(H))>0\). By (2b), \(\mathcal D(P(H))\) also has nilpotent reduction. Since
\[
           \mathcal D(P(H))=(\mathcal D_{\rm coeff}P)(H)+P'(H)\mathcal D H ,
\]
on each diagonal slot with reduced \(H\) equal to \(h\), the corresponding entry \(b_0\) of reduced \(\mathcal D H\) satisfies
\[
             0=(B_X(x,Z)\,\partial_Z\bar P)(h)+\bar P'(h)b_0 .
\]
Indeed the derivation on the residue field is \(B_X(x,Z)\partial_Z\) since \(B_Z(x,Z)=0\). Differentiating \(\bar P(h)=0\) in \(Z\) and using the simple root gives \(b_0=B_X(x,Z)h'\). Triangularization now proves (4) by multiplying diagonal entries. This argument does not require the reduced matrices to be diagonalizable.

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
