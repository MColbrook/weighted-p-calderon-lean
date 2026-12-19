module
public import ClassicalSymbolOutputJets

/-! Compactly localized actual classical symbols are jointly smooth and have
ALL output jets of the same order-one frequency growth on the WHOLE space.
True derivative-support locality treats every point outside the cutoff support.
No global extension of the unlocalized symbol is assumed. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open Set MeasureTheory CalderonN CalderonPaper
open WeightedCalderon.DistributionRegularity
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}

def localizedClassicalSymbol (m : X n → ℝ) (s : X n → X n → ℂ)
    (q : X n × X n) : ℂ := (m q.1:ℂ)*s q.1 q.2

theorem localizedClassicalSymbol_smooth
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmV : tsupport m⊆V) (hs : ContDiffOn ℝ ∞ (Function.uncurry s) (V ×ˢ univ)) :
    ContDiff ℝ ∞ (localizedClassicalSymbol m s) := by
  apply CriticalRegularity.contDiff_order_of_contDiffOn_zero_off_closed
    (⊤ : ℕ∞) (V ×ˢ (univ : Set (X n))) (tsupport m ×ˢ (univ : Set (X n)))
    (hV.prod isOpen_univ) ((isClosed_tsupport m).prod isClosed_univ)
    (prod_mono hmV Subset.rfl) _
  · exact (Complex.ofRealCLM.contDiff.comp (hm.comp contDiff_fst)).contDiffOn.mul hs
  · intro q hq
    have hy : q.1∉tsupport m := fun h => hq ⟨h,mem_univ _⟩
    simp only [localizedClassicalSymbol,image_eq_zero_of_notMem_tsupport hy,
      Complex.ofReal_zero,zero_mul]

theorem localizedClassicalSymbol_output_finite_jets
    {V : Set (X n)} {s : X n → X n → ℂ}
    (hV : IsOpen V) (m : X n → ℝ) (hm : ContDiff ℝ ∞ m)
    (hmc : HasCompactSupport m) (hmV : tsupport m⊆V)
    (H : CompactClassicalAngularSymbol V (tsupport m) 1 s) (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ (y ν : X n),∀ j≤N,
      ‖iteratedFDeriv ℝ j (fun x : X n => localizedClassicalSymbol m s (x,ν)) y‖
        ≤C*(1+‖ν‖) := by
  obtain ⟨A,hA,hRead⟩ := exists_compact_weighted_local_pullback_jet_budget
    hV hV hmc hmV (fun x : X n => x) contDiff_id.contDiffOn (fun _ hx => hx)
      (fun x => (m x:ℂ)) (Complex.ofRealCLM.contDiff.comp hm).contDiffOn N
  obtain ⟨B,hB,hJets⟩ := classicalOrderOneSymbol_output_finite_jet_bound H N
  have hSupp (ν : X n) :
      tsupport (fun x : X n => localizedClassicalSymbol m s (x,ν))⊆tsupport m := by
    apply closure_minimal _ (isClosed_tsupport m)
    intro x hx
    by_contra h
    exact hx (by simp only [localizedClassicalSymbol,
      image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,zero_mul])
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro y ν j hj
  by_cases hy : y∈tsupport m
  · have hsν : ContDiffOn ℝ ∞ (fun x : X n => s x ν) V :=
      H.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x hx => ⟨hx,mem_univ _⟩)
    exact hRead (fun x : X n => s x ν) hsν B (1+‖ν‖) hB (by positivity)
      (fun x hx i hi => hJets x hx ν i hi) y hy j hj
  · have hz : iteratedFDeriv ℝ j
        (fun x : X n => localizedClassicalSymbol m s (x,ν)) y=0 :=
      image_eq_zero_of_notMem_tsupport
        (fun h => hy (hSupp ν ((tsupport_iteratedFDeriv_subset j) h)))
    rw [hz,norm_zero]
    positivity

end WeightedCalderon.GreenSource
