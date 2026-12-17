import EntropyRealPowers.Main
import EntropyRealPowers.OrbitEstimates
import EntropyRealPowers.ReturnEstimates
import EntropyRealPowers.ComparisonResults
import EntropyRealPowers.EntropyCore
import EntropyRealPowers.LapSubdivision
import EntropyRealPowers.ShortOrbits
import EntropyRealPowers.GuideExamples
import EntropyRealPowers.FiveSteps
import EntropyRealPowers.SignedExamples
import EntropyRealPowers.LogEstimates
import EntropyRealPowers.ReturnExamples
import EntropyRealPowers.LogRemainder
import EntropyRealPowers.MeetingEstimates
import EntropyRealPowers.Statements
import EntropyRealPowers.StatementProofs
import EntropyRealPowers.HistoricalCrossing
import EntropyRealPowers.HistoricalPullback
import EntropyRealPowers.HistoricalPolynomial
import EntropyRealPowers.HistoricalSeriesConjugacy
import EntropyRealPowers.HistoricalQuadratic

/-!
# Entropy and hyperbolicity for real critical orders

Import this module for the full library. In the namespace `RealPowers`,
the four introductory theorems are `monotonicity_of_entropy`,
`density_of_hyperbolicity`, `positive_transversality` and `speed_of_preimages`.
For the statements at the least period and along a fixed local branch,
see `transversality_at_period` and `preimage_speed_at_parameter`.

For the statements with all definitions in place, import just
`EntropyRealPowers.Statements`. The proofs are in `EntropyRealPowers.StatementProofs`.
The file `ProofIndex.md` links every numbered result of the manuscript
to the relevant declarations.
-/
