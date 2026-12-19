module
public import production_contract_full.BoundaryVariationStatements
public import FullPaperOriginalSuperquadraticVariation
public import FullPaperOriginalSingularVariation
public import FullPaperWholeSingularVariation
public import FullPaperBoundaryC2HolderSourceBridge
/-! Intrinsic smooth boundary data in both strict ranges. The genuine compact
ambient source lift is fixed before ALL original weak states. Every intrinsic
smooth variation is covered by the proved equivalence with compact ambient
smooth restrictions. The singular whole-frontier case uses a constructed
unity cutoff and has the unlocalized actual energy quotient. -/
@[expose] public noncomputable section
namespace PalomarPaper
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem smoothBoundaryFunction_iff_compact_test {m : ℕ}
    (D : SmoothBoundedDomain (m+1))
    (f : frontier (D.carrier : Set (Space (m+1))) → ℝ) :
    SmoothBoundaryFunction D f ↔
      ∃ K : SmoothTest (⊤ : TopologicalSpace.Opens (Space (m+1))),
        ∀ P : frontier (D.carrier : Set (Space (m+1))),K P=f P := by
  constructor
  · intro hf
    obtain ⟨H,hH,hHC,hVal⟩ := (smoothBoundaryFunction_iff_compact_ambient D f).mp hf
    exact ⟨⟨H,hH,hHC,subset_univ _⟩,hVal⟩
  · rintro ⟨K,hK⟩
    exact (smoothBoundaryFunction_iff_compact_ambient D f).mpr
      ⟨K.toFun,K.contDiff,K.hasCompactSupport,hK⟩

theorem second_variation : SecondVariation := by
  constructor
  · intro m D f
    exact smoothBoundaryFunction_iff_compact_test D f
  · intro m D hn p hp hne γ hγ f hf
    obtain ⟨f0,hf0⟩ := (smoothBoundaryFunction_iff_compact_test D f).mp hf
    refine ⟨f0,hf0,?_⟩
    intro u a0 hu ht
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp.le⟩
    by_cases hpGt : 2 < p
    · obtain ⟨w,hw,hwc,hWeak,hEq,hAE,hGAE,hReg,B,hB⟩ :=
        superquadratic_second_variation D hn p hpGt γ hγ f0.toFun f0.contDiff u a0 hu ht
      refine ⟨w,⟨hw,hwc,hWeak,hEq,hAE,hGAE,hReg⟩,?_,?_⟩
      · intro P
        exact (hEq P.property).trans (hf0 P)
      · rw [if_pos hpGt]
        exact ⟨B,hB⟩
    · have hpLt : p < 2 := by
        rcases lt_or_gt_of_ne hne with hh | hh
        · exact hh
        · exact False.elim (hpGt hh)
      obtain ⟨w,hw,hwc,hWeak,hEq,hAE,hGAE,hReg,hLoc⟩ :=
        singular_second_variation D hn p hp hpLt γ hγ f0.toFun f0.contDiff u a0 hu ht
      refine ⟨w,⟨hw,hwc,hWeak,hEq,hAE,hGAE,hReg⟩,?_,?_⟩
      · intro P
        exact (hEq P.property).trans (hf0 P)
      · rw [if_neg hpGt]
        exact ⟨hLoc,fun hNE => exists_whole_singular_boundary_variation D hp γ f0.toFun w hw hNE hLoc⟩

end PalomarPaper
end
