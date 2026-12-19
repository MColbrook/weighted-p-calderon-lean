module
public import production_contract_full.ExteriorTraceVocabulary
/-! The full rough jet and partial-trace carriers have their literal inherited
L2 graph metric. These instances introduce no completion or smooth subspace. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory TopologicalSpace
open scoped ENNReal
set_option autoImplicit false

instance hkGraphMetricSpace {n k : ℕ} {Ω : Set (Space n)} : MetricSpace (Hk n k Ω) :=
  inferInstanceAs (MetricSpace {U : HkAmbient n k Ω // IsHkJet U})

instance partialOuterH1GraphMetricSpace {n : ℕ} (Ω : Opens (Space n))
    (S : Set (Space n))
    (T : Hk n 1 (Ω : Set (Space n))→Lp ℝ 2 (surfaceMeasureOn Ω)) :
    MetricSpace (PartialOuterH1 Ω S T) :=
  inferInstanceAs (MetricSpace
    {U : Hk n 1 (Ω : Set (Space n)) // OuterTraceZero Ω S T U})

end PalomarPaper
end
