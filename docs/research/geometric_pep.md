# An exact geometric best response and a compact interval certificate

16 December 2026, cycle 14. Locally derived candidate results; external
priority remains open. This note refines the geometric-law upper bound in
periodic_pep.md. The finite-law operational upper guarantee and closed formula
are now Lean checked. General attainment and the representation lower bound
have written proofs. Classical Bayesian conditioning, Bellman induction,
geometric memorylessness and integer arithmetic are established tools.

## The exact fixed-law value

Use the same fixed-scalar endpoint game, with left action iff K<=s and
the actual global comparator (T-|s_T|)/2. Let G_T be the largest expected
regret against the particular bilateral-geometric law
P(K=-r)=P(K=1+r)=2^(-r-2), r>=0. This is a fixed-law best response;
G_T is an upper bound on the minimax value V_T, rather than a new exact
formula for V_T.

**Theorem.** G_1=1/2, G_2=3/4. For T=3q+3+j, q>=0 and j in {0,1,2},

\[
 G_T=T/2-C_{T\bmod2}+d_j2^{-q},\qquad
 (C_0,C_1)=(5/6,2/3),\quad(d_0,d_1,d_2)=(13/24,7/12,5/12).
\]

In particular the remainder halves exactly when T increases by three.
Combining this upper bound with the four-policy lower theorem gives the
same interval as the previous full geometric DP at T=16,24,32. The
remainder sharpens the coarser 2^-max(0,floor((T-2)/3)) guarantee.

### Known cells and deliberately wrong predictions

Write F_K(s)=s-1 for s>=K and s+1 otherwise. On integers of a fixed
parity, this map is nonexpansive. Points separated by two map either to
equal points or points separated by two. Thus a wrong known prediction
changes the eventual greedy score by at most two, while costing one
mistake. It cannot improve |s_final|-2 mistakes. The exact known-cell
value over n remaining rounds is |F_K^n(s)|, attained by correct
predictions throughout. This statement includes terminal overshoots.

### A one-sided posterior and its value envelope

Before the first change from the initial action, reflect so that all
observations are left. Let the smallest observed threshold be -r. The
posterior is K=-r-G, G geometric with parameter 1/2. Parameterize the
current score as s=d-r-1, d>=0. A new outward query occurs at d=0;
at d>=1 the action is already known to be left.

Normalize the remaining objective as |s_final|-2 mistakes. Define

\[
 b_0=b_1=1,\quad b_2=1/2,\qquad
 b_{n+3}=\frac{b_n-\mathbf1_{n\ {\rm even}}}{2}.
\]

Its exact one-sided value is

\[
 P_n(r,d)=
 \begin{cases}
 |d-r-1-n|,&n\le d,\\
 r+b_{n-d},&n>d.
 \end{cases}
\]

Here is a complete Bellman verification. Induction in steps of three
gives -1<=b_n<=1 and b_(n+2)<=b_n. At a known comparison, correct play
has value P_n(r,d) from state (r,d+1) with n+1 rounds remaining.
Wrong play has value at most P_n(r,d+2)-2<=P_n(r,d). When n<=d this
is the absolute-value bound for points separated by two. If d<n<=d+2,
substitution uses b_1=1 and b_2=1/2. If n>d+2, the bounds -1<=b<=1
prove the same inequality. Therefore correct play attains the envelope
throughout the known region; a costly delay gives no improvement.

At d=0, the query is fair. A changed action identifies K=-r; an unchanged
action gives posterior r+1. With n+1 rounds remaining, charging the
initial side has value

\[
 \tfrac12\{P_n(r+1,0)+|F_{-r}^n(-r-2)|-2\}.
\]

Charging the opposite side has value

\[
 \tfrac12\{P_n(r+1,2)+|F_{-r}^n(-r)|-2\}.
\]

For n=0,1 the first choice attains r+b_(n+1). For n>=2 the second
choice attains it, and the first is bounded by it because b_n<=b_(n-2).
The greedy terminal values are r+(n mod 2), with an extra two only
for n=0 at -r-2. These two explicit terminal cases are essential.
This verifies both Bellman choices and supplies an attaining policy.

### Root value and the public best-response policy

Fix either first prediction. With probability one half it is correct,
leaving one-sided state (r,d)=(0,0); otherwise there is one first mistake,
and the reflected state is (0,2). Hence for T>=3,

\[
 G_T=T/2-1/2+(b_{T-1}+b_{T-3})/4.
\]

Substitution gives the stated bases at T=3,4,5, and the recurrence gives
the displayed three-round halving of G_T-T/2+C_(T mod 2).

The attaining public controller charges the known action. At each new
outward query it charges the opposite of the initial side if at least
three rounds remain, and the initial side in the final one or two rounds.
An observed change determines the cell; subsequent predictions are
correct. The policy uses the remaining horizon and public frontier only.
It is a best response to this geometric law, not the law-independent
four-policy lower certificate for every private law.

Depth cap T-1 preserves every T-round comparison history. In the proof,
an n-round one-sided subproblem has a cap at least n; each new query splits
off its first atom with mass 1/2 and reduces both cap and remaining horizon
by one. Thus finite induction proves the same guarantee directly for the
2T-atom capped law. No infinite optional-stopping step or latent-entropy
equivalence is needed.

## Formal and execution scope

GeometricScalar.lean supplies the public prediction tree, reuses the existing
trace container and path-regret model, and expands its capped expectation
into explicit positive dyadic weights. Its normalization is proved.
Plan.run_periodic embeds the existing periodic controller without changing
its actual executions. The common endpoint-comparator algebra is factored
into SharedPerturbation; earlier public theorem signatures are preserved.

GeometricBellman.lean proves the envelope against both predictions at every
node of every finite tree, with cap at least the remaining horizon. It
proves the three-round recurrence and its closed quotient/residue form.
Convergence/OnlineLearning/GeometricPerturbation.lean connects this to the
original actual regret in expected_regret_le_closed. The exhibited finite
law has unit rate and integer sites; positive-rate rescaling is the usual
written comparison-cell equivalence. General measure-level minimax
integration, the limiting infimum/supremum and all-horizon attainment are
not thereby Lean formalized.

Regressions include an executed three-round attaining tree, the universal
T=32 bound 31063/2048, the earlier 91/6 lower bound, and a billion-round
specialization retaining its dyadic power symbolically. The streaming
response has separate exact execution evidence: 1,536 trajectories and
94,304 decisions over 20 horizons through 128, covering both initial
predictions and all comparison cells. An independent public-bounds checker
verifies each global comparator and all 40 fixed-law value equalities using
a maximum recurrence. Finite tests supplement the written attainment proof.

## Representation and computation

The exact reduced denominator of G_T is 2^e, where e=q+3 for j=0 and
e=q+2 for j=1,2. The bases have odd numerators. The root recurrence is

\[
 G_{T+3}=\tfrac12G_T+
 \begin{cases}(T+5)/4,&T\ {\rm even},\\(T+4)/4,&T\ {\rm odd}.
 \end{cases}
\]

Since e>=2, the added numerator at each step is even and the inherited
numerator odd. The reduced denominator therefore doubles every three
rounds. Writing the exact rational explicitly needs Theta(T) denominator
bits. The arithmetic-operation count alone cannot justify logarithmic
bit cost for that output.

A symbolic certificate instead stores the horizon, parity-dependent
center, one of three constant coefficients and the exponent q. Its
variable fields require O(log T) bits. A fixed theorem interprets the
finite geometric law and the four public lower policies, so the certificate
can avoid explicit weight lists and flow/state graphs. Expanding it into
an ordinary rational still incurs the output cost above.

These are encoding-specific bounds, not a lower bound for all exact-number
representations. Performance comparisons must state whether a fixed
verified theorem library is reused, and separately charge compilation or
kernel replay when included. A small certificate does not make that setup
free. The [controlled cost ledger](VALIDATION_CYCLE14.md) compares 18 jobs
with identical intervals. At T=32, fixed-theory queries take 0.058781 versus
1.191831 seconds, with 1,002 versus 32,687 proof bytes. Cached build and median
kernel replay add 30.269070 seconds before reuse, with substantially larger
sampled setup memory. This improves the repeated-query point while retaining
the first-use and peak-memory tradeoffs; clean compilation is not timed.
