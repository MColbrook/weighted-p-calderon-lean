module
public import ComplexMixedJointJets

/-! Rapid bounds for ordinary angular mixed jets of an actual smoothing
symbol. The derivative nesting is converted by genuine product-jet
reconstruction; all constants precede every point and covector. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.OscillatoryKernel
open Set CalderonN CalderonPaper
open WeightedCalderon.DistributionRegularity WeightedCalderon.GreenSource
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smoothing_symbol_angular_mixed_decay
    (a : E × E → ℂ) (ha : IsSmoothingSymbol a) (j l N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ξ : E),
      (1+‖ξ‖)^N * ‖angularMixedJet j l (fun x ξ => a (x,ξ)) x ξ‖ ≤ C := by
  let k := j+l
  let f (q : E × E) := a (q.2,q.1)
  have hf : ContDiff ℝ ∞ f :=
    ha.1.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨B,hB,hJoint⟩ := exists_complex_mixed_to_joint_jet_bound
    (P := E) (E := E) k
  choose C hC hBound using
    (fun u v : Fin (k+1) => ha.2 v.val u.val N)
  let D : ℝ := 1+∑ u : Fin (k+1),∑ v : Fin (k+1), C u v
  have hD : 0 < D :=
    lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun u _ =>
        Finset.sum_nonneg (fun v _ => (hC u v).le))))
  have hCD (u v : Fin (k+1)) : C u v ≤ D := by
    have hv := Finset.single_le_sum
      (fun v (_ : v ∈ (Finset.univ : Finset (Fin (k+1)))) => (hC u v).le)
      (Finset.mem_univ v)
    have hu : (∑ v : Fin (k+1), C u v) ≤
        ∑ u : Fin (k+1), ∑ v : Fin (k+1), C u v :=
      Finset.single_le_sum
      (fun u (_ : u ∈ (Finset.univ : Finset (Fin (k+1)))) =>
        Finset.sum_nonneg (fun v _ => (hC u v).le))
      (Finset.mem_univ u)
    exact hv.trans (hu.trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨B*D,mul_pos hB hD,?_⟩
  intro x ξ
  let w : ℝ := (1+‖ξ‖)^N
  have hw : 0 < w := by dsimp only [w]; positivity
  have hm (u : ℕ) (hu : u ≤ k) (v : ℕ) (hv : v ≤ k) :
      ‖angularMixedJet u v (fun ξ x => f (ξ,x)) ξ x‖ ≤ D/w := by
    let iu : Fin (k+1) := ⟨u,by omega⟩
    let iv : Fin (k+1) := ⟨v,by omega⟩
    apply (le_div_iff₀ hw).mpr
    have h := (hBound iu iv x ξ).trans (hCD iu iv)
    simpa only [angularMixedJet,f,w,mul_comm] using h
  have hFull := hJoint f hf ξ x (D/w) (div_nonneg hD.le hw.le) hm
  have hAngle := norm_angularMixedJet_le_swapped_joint
    (P := E) (E := E) (F := f) isOpen_univ hf.contDiffOn
    x ξ (mem_univ _) j l
  have hTotal :
      ‖angularMixedJet j l (fun x ξ => a (x,ξ)) x ξ‖ ≤ B*(D/w) :=
    hAngle.trans hFull
  calc
    _ ≤ w*(B*(D/w)) := mul_le_mul_of_nonneg_left hTotal hw.le
    _ = B*D := by field_simp

end WeightedCalderon.OscillatoryKernel
