# A split-interval inverse limit with the epsilon-premap property

R56 review draft, 16 December 2026. **R57 verification update: the core theorem and exact-statement integration passed. Independent review remains pending. See [R57 certification](CERTIFICATION_R57.md).** The normalization below now follows the exact ramp induction used in the formalization; scalar repair uses bounded Tietze extension. R45 replaces the rational polygon category of R44 by a countable dense submonoid of split continuous self-maps. The aim is to simplify formalization without weakening the statement.

## Theorem (proposed)

There is a nondegenerate compact connected metric space Y containing an embedded arc such that, for every continuous surjection q:Y→X onto any nondegenerate metric continuum and every ε>0, some self-homeomorphism h of Y satisfies

sup_{z∈X} diam (q∘h)^{-1}(z) < ε.

If correct, this is a negative answer to both Lewis's epsilon-premap characterization question (2007, Question 13) and Problem 16 of Cichoń–Krupski–Omiljanowski (2008). The proof does not identify this space with any stationary tent inverse limit.

## 1. Split maps and a countable amalgamating family

Write I=[0,1] and let S be the set of all continuous f:I→I admitting a continuous right inverse s_f:I→I. Every f is onto and every section s_f is an embedding (because f∘s_f=id). In particular s_f(I) is a closed subinterval, and the restriction of f to it is a homeomorphism onto I. Conversely every such full branch provides a section. Thus both descriptions of S are equivalent. S contains id and is closed under composition, with section s_g∘s_f for f∘g.

**Amalgamation.** For f,g∈S, choose their sections and consider the paths A(t)=(t,s_g(f(t))) and B(t)=(s_f(g(t)),t) in M={(x,y):f(x)=g(y)}. They meet at A(s_f(0))=B(s_g(0)). A continuous path γ on I is obtained on the four quarters by traversing A from 0 to 1, A from 1 to s_f(0), B from s_g(0) to 0, and B from 0 to 1, with affine time changes. The meeting values agree even if an intermediate traversal is constant. Its coordinate maps u,v satisfy f∘u=g∘v. On the first quarter u(t)=4t, and on the last quarter v(t)=4t−3; hence u,v are split maps, with explicit sections t↦t/4 and t↦(t+3)/4. No openness, monotonicity of f or g as a whole, or finite critical point assumptions occur.

The compact-open topology on C(I,I) is second countable and agrees with the uniform metric. The subspace S is second countable and separable; choose a countable dense subset D. Fix one amalgamation pair (u_{f,g},v_{f,g}) for every (f,g)∈S². Define C_0=D∪{id}, and C_{n+1}=C_n∪{fg:f,g∈C_n}∪{u_{f,g},v_{f,g}:f,g∈C_n}. Each C_n is countable by induction (image of a countable Cartesian square). C=∪_n C_n is countable, contains id, is dense in S, and is closed under composition and the chosen amalgamation witnesses. This is because any two members occur together at some stage. No claim is made that C is all of S.

## 2. Universal inverse sequence and its arcs

Enumerate C by e:ℕ→C surjectively (repetitions allowed). At stage n, take (i,k)=unpair(n) using the standard pairing bijection, so i≤n. With B_i^n=b_i∘…∘b_{n−1} (identity for i=n), apply amalgamation to B_i^n and e(k), choose u,v with B_i^n∘u=e(k)∘v, and set b_n=u. Every pair (i,k) occurs, so the resulting coherent system satisfies

(E) For every i and f∈C, there are j>i and v∈C with B_i^j=f∘v.

Let Y={(x_n)∈I^ℕ:b_n(x_{n+1})=x_n}. This is closed in the compact countable product, hence compact metrizable. The sets imposing the first n relations are compact connected: they are homeomorphic to the product of I at coordinate n and freely chosen tail coordinates. Their nested intersection is nonempty and connected. All projections π_n are onto by the existence of sections of b_n. Thus Y is a nondegenerate metric continuum. Use d(x,y)=∑_{i≥0}2^{−i−1}|x_i−y_i|.

Fix one continuous section s_n of each b_n for the remainder of the proof. Define σ_m:I→Y by (σ_m(t))_i=B_i^m(t) if i≤m, and by s_{i−1}∘…∘s_m(t) if i>m. These coordinate formulas are compatible and continuous. π_mσ_m=id, so σ_m is an embedding. In particular σ_0(I) is an arc and Y is not hereditarily indecomposable; hence it is not homeomorphic to the pseudo-arc. This exclusion uses an actual nondegenerate arc, not merely a nontrivial connected subset.

For m≥l the section identities give σ_mπ_mσ_l=σ_l: below m the coordinates are forced by the bonds and above m they are obtained using the very same sections. Also d(y,σ_mπ_m(y))≤2^{−m−1}. Given ε>0, choose N with tail weight <ε/4, then δ>0 so that |π_N(x)−π_N(y)|<δ implies the first N+1 terms sum to <ε/4, using uniform continuity of the finitely many B_i^N. Consequently d(x,y)<ε/2.

## 3. Exact transport

For N,m and p∈C, apply (E) to p at N to get n_0>N and v_0 with B_N^{n_0}=p v_0. Put m_0=m. Inductively apply (E) at m_j to v_j and at n_j to w_j, obtaining

B_{m_j}^{m_{j+1}}=v_j w_j,    B_{n_j}^{n_{j+1}}=w_j v_{j+1}.

Both sequences are strictly increasing. Prescribe π_{m_j}h=v_jπ_{n_j} and π_{n_j}k=w_jπ_{m_{j+1}}. The identities imply adjacent compatibility for each prescription, and hence compatibility for all indices by composition. The prescriptions determine unique points in Y: to obtain an omitted coordinate i, apply B_i^{a_j} to any prescribed coordinate with a_j≥i. Independence of choice follows from compatibility. The resulting maps h,k are continuous because each coordinate is a continuous composite. On the indicated cofinal sequences, hk and kh are identities by the two displayed factorizations. A cofinal sequence separates points because an earlier coordinate is a function of any later one. Thus h,k are inverse homeomorphisms, and pπ_m h=pv_0π_{n_0}=π_N.

## 4. Scalar normalization for every continuous nonconstant interval function

**Lemma.** For every nonconstant continuous r:I→ℝ and η>0 there exist a continuous H:ℝ→I and an embedding e:I→I such that |H(r(e(t)))−t|<η for all t∈I.

Choose two ordered parameter points with unequal values. If necessary replace r by −r, and at the end replace H(z) by H(−z). There is then an interval with final value greater than initial value. Let a be the last minimizer of r on this interval, and b its final point. Thus a<b and r(t)>r(a) for a<t≤b.

Write R_{u,v}(z)=max(0,min(1,(z−u)/(v−u))) for u<v. We prove by induction on n≥0 that for every c∈(a,b] there are continuous nondecreasing H_n,L_n:ℝ→[0,n] with H_n(r(a))=L_n(a)=0, with H_n(r(t))=L_n(t)=n on [c,b], and with |H_n(r(t))−L_n(t)|≤1 on [a,b]. For n=0 use zero functions. For the successor, the minimum of r on [c,b] is strictly greater than r(a). Choose r(a)<α<β<min r([c,b]). By continuity at a choose u∈(a,c) so that r(t)≤α on [a,u]. Apply the induction hypothesis with cutoff u and add R_{α,β} to H_n and R_{u,c} to L_n. On [a,u] the two new summands vanish; on [u,b] the old sums are both n. Thus the error stays at most one, and saturation on [c,b] is immediate.

Choose n≥1 with 2/(n+1)<η and take c=b. Set H=H_n/n and L=(L_n+R_{a,b})/(n+1). The function L is strictly increasing on [a,b], with endpoint values 0,1. Moreover,

(n+1)(H(r(t))−L(t))=H_n(r(t))−L_n(t)+H(r(t))−R_{a,b}(t).

The absolute difference is at most 2/(n+1). Thus e=(L|_[a,b])^{-1} is the required embedding. The endpoint identities are exact: H(r(e(0)))=0 and H(r(e(1)))=1. No monotone subinterval of r was assumed. ∎

## 5. Scalar approximation on Y using S and its dense family C

Let F:Y→ℝ be continuous and nonconstant and let η>0. Since σ_lπ_l approximates id uniformly, Fσ_lπ_l→F uniformly by compactness, so Fσ_l is nonconstant for some l. Apply the interval lemma to r=Fσ_l with error <η/4, obtaining H,e. Fix H before increasing the coordinate index. Choose m≥l large enough that ||HF−HFσ_mπ_m||∞<η/4 by uniform continuity of HF.

Let c=HFσ_m:I→I and j=π_mσ_l e:I→I. The identity B_l^m j=e shows that j is injective, hence an embedding. By coherence σ_mπ_mσ_l=σ_l, we have cj=Hre, so |c(j(t))−t|<η/4.

Define D on the closed set j(I) by D(j(t))=t−c(j(t)). It is well-defined and continuous, and |D|≤η/4. The bounded Tietze extension theorem extends D continuously to I with the same bound. Set g(z)=max(0,min(1,c(z)+D(z))). Clamping cannot increase distance to a point of I, so ||g−c||∞≤η/4; moreover gj=id exactly. Thus g∈S. Since C is uniformly dense in S, choose p∈C with ||p−g||∞<η/4. The sum of the three errors is at most 3η/4<η, proving ||HF−pπ_m||∞<η. This is the entire scalar approximation step. In particular H is fixed before the choice of m; no monotonicity of the original scalar or lower bound on the width of a regular-value band is assumed. ∎

## 6. Conclusion, including all target continua

Let q:Y→X be an arbitrary continuous surjection onto a nondegenerate metric continuum. Pick distinct points a,b∈X and set φ(z)=d_X(z,a). Then F=φq is continuous and nonconstant by surjectivity. For a given ε>0 choose N,δ as in Section 2. Apply Section 5 with η=δ/3 to obtain H,m,p, then Section 3 to obtain h with pπ_m h=π_N. Hence for all x∈Y,

|Hφq h(x)−π_N(x)|<δ/3.

For qh(x)=qh(y), the scalar terms coincide, so |π_N(x)−π_N(y)|<2δ/3<δ and d(x,y)<ε/2. Every fibre diameter is at most ε/2, strictly below ε. qh is continuous and onto. The universal quantifiers on q, X, ε are therefore discharged without any finite-support, local-connectivity, dimension, or factorization condition. Nondegeneracy of X is necessary (a singleton target cannot have arbitrarily small fibres). Y contains an arc by Section 2. This proves the proposed classical statement. ∎

## 7. Independent consistency check: indecomposability

The constructed Y is indecomposable, as required by Observation 17 of Cichoń–Krupski–Omiljanowski. Suppose Y=A∪B with proper subcontinua A,B. At some common level i both projected intervals are proper: if all projections of a closed subset are full, compactness and compatibility force the subset to be all of Y. Choose missing values a∉π_i(A), b∉π_i(B), at positive distances from the respective intervals. The full tent map T(t)=1−|2t−1| belongs to S. Choose p∈C uniformly closer to T than half the smaller of those distances. By (E), B_i^j=pv for some j>i and v∈C. The intervals v(π_j(A)), v(π_j(B)) cover I. At least one contains [0,1/2] or [1/2,1], so its image under T is all of I. If it is the first interval, its image under p contains a value closer to a than the distance from a to π_i(A), a contradiction; the second case uses b. Thus Y is indecomposable. This auxiliary argument is not used in the main theorem and is not yet a separate Lean certificate.

## 8. Scope and verification

The formal target in Topology by Example, `LewisEpsilonPremapCharacterizesPseudoArc`, quantifies over metrizable topological targets rather than explicit metrics. Classically this is equivalent by choosing a compatible metric; formal integration must implement that bridge and the fact that the pseudo-arc admits no embedded nondegenerate interval. The local `Counterexample` definition is not a proof of the existence theorem. The first obligation, `CichonR45.counterexample : CichonR45.Counterexample`, and all six further core release-gate declarations have now passed Lean, using only the standard axioms (see CERTIFICATION_R53.md). The exact upstream declaration and the strict-diameter variant passed the separate R57 integration workflow.

The construction is related to projective Fraïssé methods, but it does not apply the all-surjections Fraïssé theorem for the pseudo-arc: the split maps have an additional right-inverse restriction essential to the embedded arc. Prior work and priority require independent literature review. See PUBLICATION_AUDIT_R51.md for the bibliographic audit, related work, and unresolved validation obligations. The upstream adapter was verified in a separate toolchain; see [R57 certification](CERTIFICATION_R57.md). No submission or claim of priority has been made.
