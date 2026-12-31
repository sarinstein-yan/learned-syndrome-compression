# Formal statements

All public aliases are in the `Predecoder` namespace. Use `#check` with an alias to inspect its arguments. The kernel replay covers the mathematical library and local proofs when invoked with `./verify.sh --fresh`. What the paper calls an explanation of a cluster within the budget is a certificate here, the cluster rule with m = t is the certified rule, and its correction weight m is a budget.

| Statement | Aliases and scope |
|---|---|
| Binary Bayes risk and exponent | `T1_bayes`, `T1`, `T1_iff`, `T1_perfect`. Costs are natural numbers. Positive two-sided history bounds suffice for finite order. Without any collision the optimum is zero. |
| Leading term | `T1_cell` proves the cell expansion with an error of order p raised to the next power for independent locations. `T1_prefactor` gives the limit after dividing optimal risk by the leading power. The function `Channel.contribution` selects the rarer side or the smaller coefficient at a tie. `Channel.independent_limit` supplies the history limit with the selected rates factored out. |
| Multiple logical observables | `T1_multiple` allows a finite nonempty outcome alphabet and randomized decisions. The threshold is the first budget reaching two distinct outcomes at a common message, counting equal costs separately. |
| Full record and compression | `T1_record` assumes histories split on active locations and equal-record opposite histories compose into an undetected flip on a subset of their union. `T1_compression` carries a record collision to both messages. `T1_ordering` orders the first pipeline failure, residual and full-message collisions and the full record exponent. |
| Finite samples | `T4`, `T4_confidence` use independent shots from one fixed distribution and invert the oracle error-count tail. |
| Certified reduction | `Graph.Minimal.agree`, `Graph.reduce_bundle`, `T2_lower`. Certificates must reproduce the entire group. Any minimum edge-count explanation works, including ties. |
| Open paths and sharpness | `T2_geometry` derives geodesicity for two legs of a shortest open logical path with opposite labels. `Graph.Paths` encodes shortest paths via a first hop. `T2_upper`, `T2`, `T2_risk`, `T2_iff` use the resulting arms. `T2_fraction` takes the complete exponent to infinity. |
| Visibility | `T2_diameter` uses a simple logical chain with additive left-boundary reference labels. `T2_network` needs joint visibility bounded only along each arm and correct isolated responses. `T2_field` derives both conclusions from one minimum open chain with prefix labels, constructing the additive reference and both geodesic arms. |
| Hidden detectors | `T2_hidden_lower` uses the smaller radius. `T2_hidden_upper` and `T2_hidden_network` use a single hidden center and a buffer of width zero. |
| Safety | `T3b`, `T3b_volume`, `T3_degree` use an empty-input bypass and a bound on joint occurrence at t+1 distinct sites. `T3_independent` derives it from independence. The detector incidence bound uses a complete site list. `T3_iff` proves necessity and sufficiency on minimum open paths of either parity for positive budgets and linking distances. |

The proofs take the circuit-to-graph representation and its hypotheses as inputs. Circuit extraction, floating-point decisions, numerical confidence endpoints and empirical results are outside the kernel.
