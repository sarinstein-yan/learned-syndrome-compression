module

public import Predecoder.Bayes
public import Predecoder.Path
public import Predecoder.HiddenGaps
public import Predecoder.Transfer
public import Predecoder.Untrusted
public import Predecoder.Record
public import Predecoder.Expansion
public import Predecoder.Fraction
public import Predecoder.Outcomes

@[expose] public section

/-!
# Interface and certification theorems

The public names below are theorem aliases, preserving the full checked
statements and hypotheses. Use #check on a name to inspect its signature.
The final commands list all axioms used by the declarations.
-/

namespace Predecoder

/-- T1. The infimum of randomized risks is the sum of binary cell minima. -/
alias T1_bayes := Sampling.optimal_eq

/-- T1. For finite collision order, uniform per-history bounds give the
right-hand small-noise Theta law for the optimal randomized risk. -/
alias T1 := Channel.theta

/-- T1. Order at least t+1 is equivalent to uniform separation through t. -/
alias T1_iff := Channel.separation

/-- T2(i). An arbitrary minimum-cost residual explanation, including any
choice at ties, succeeds below threshold on every graph. -/
alias T2_lower := Graph.matching

/-- T2(ii). If the radius covers a gap, two geodesic arms with opposite
labels force an equal-residual, opposite-target collision. -/
alias T2_upper := Graph.collision

/-- T2. Rule(m,l) realizes exactly the capacity order when m ≤ l on the
open-path geometry. The order is the least feasible collision budget. -/
alias T2 := Graph.sharp

/-- T2. End-to-end risk law on finite subsets of actual fault locations.
An edge type must be available at some location. -/
alias T2_risk := Graph.Sites.risk_law

/-- T2. Rule(m,l) has full residual-only order iff l ≥ t, even for l < m. -/
alias T2_iff := Graph.full_iff

/-- T2. A network correcting each eligible lone cluster must have joint
visibility diameter at least 2m-1 on a straight logical path. -/
alias T2_diameter := Graph.Straight.diameter

/-- T2. A bounded-diameter edge network with correct isolated responses
forces a residual collision at or below the capacity threshold. -/
alias T2_network := Graph.Sites.network_bound

/-- Hidden detectors (i). Matching at any tie is correct below the
threshold using the smaller of the guard and linking radii. -/
alias T2_hidden_lower := Graph.guarded_coarse

/-- Hidden detectors (ii). A single hidden center forces a collision by t+1-m. -/
alias T2_hidden_upper := Graph.guarded_upper

/-- Hidden detectors (ii). Any blind encoder correcting the blank and
eligible singletons incurs a collision by t+1-m without a locality premise. -/
alias T2_hidden_network := Graph.blind_collision

/-- T3(b). For l ≥ t the certified rule on a sparse record returns the empty
residual and the correct logical frame. -/
alias T3b := Graph.Sparse.certified

/-- T3. With an empty-input bypass, robustness against every downstream
map on a minimum open logical path is equivalent to m = t and l ≥ t. -/
alias T3_iff := Graph.robust_iff

/-- T3(b). The certified rule has failure mass at most V D^(2t) q^(t+1)
for any later map preserving the empty-input bypass. -/
alias T3b_volume := Graph.Sites.volume_certified

/-- T4. The expected sum of minority counts on N i.i.d. shots is bounded
by N times the binary Bayes error. -/
alias T4 := Sampling.expectation

/-- T4. Inverting a Bernoulli-product upper tail at the observed minority
count gives a one-sided lower confidence bound with undercoverage ≤ alpha. -/
alias T4_confidence := Sampling.confidence

alias T1_cell := Channel.expansion
alias T1_prefactor := Channel.prefactor
alias T1_multiple := Outcomes.theta
alias T1_perfect := Channel.zero_risk
alias T1_record := Channel.record_order
alias T1_compression := Channel.compressed
alias T1_ordering := Channel.ordering
alias T2_field := Graph.Chain.field
alias T2_fraction := fraction
alias T2_geometry := Graph.open_path
alias T3_independent := Graph.Sites.independent_noise
alias T3_degree := Graph.Sites.incidence_bound

#print axioms T1_bayes
#print axioms T1
#print axioms T1_iff
#print axioms T2_lower
#print axioms T2_upper
#print axioms T2
#print axioms T2_risk
#print axioms T2_iff
#print axioms T2_diameter
#print axioms T2_network
#print axioms T2_hidden_lower
#print axioms T2_hidden_upper
#print axioms T2_hidden_network
#print axioms T3b
#print axioms T3_iff
#print axioms T3b_volume
#print axioms T4
#print axioms T4_confidence
#print axioms T1_cell
#print axioms T1_prefactor
#print axioms T1_multiple
#print axioms T1_perfect
#print axioms T1_record
#print axioms T1_compression
#print axioms T1_ordering
#print axioms T2_field
#print axioms T2_fraction
#print axioms T2_geometry
#print axioms T3_independent
#print axioms T3_degree

end Predecoder
