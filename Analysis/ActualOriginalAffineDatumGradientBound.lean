module
public import ActualAffineDatumUniformCappedFamily
public import ActualOriginalGradientBoundOfCappedFamily
public import CanonicalCappedParameters
/-! Literal D020: ONE finite original weak-gradient bound before ALL |t|<=1.
The cap family, its energy/Moser budget, actual scalar limit, original-p
trace/PDE and uniqueness are all constructed. No unknown-family bound or
regularity certificate is supplied. Codex AI.
The supporting native cap/variational/trace proofs are attributed upstream. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem exists_actual_original_uniform_affine_gradient_bound {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f h : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ∃ N : ℝ, 0 < N ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ (u : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ u g →
        SameTrace D.carrier p u (f+t•h) g (gradient (f+t•h)) →
        ∀ᵐ x ∂volume.restrict (D.carrier : Set (Space n)), ‖g x‖ ≤ N := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨E,N,hE,hN,hFamily⟩ :=
    exists_actual_uniform_affine_original_weight_capped_family D hn p hp γ hγ f h hf hh
  refine ⟨N,hN,?_⟩
  intro t ht
  obtain ⟨G,hbase,hgrad,hCapFamily⟩ := hFamily t ht
  have hFamilySeq j := hCapFamily (canonicalCappedEpsilon j)
    (canonicalCappedEpsilon_pos j) (canonicalCappedEpsilon_le_one j)
    (canonicalCappedUpper j) (canonicalCappedUpper_ge_one j)
  choose U htrace hweak hsize henergy hbound using hFamilySeq
  exact actual_original_gradient_bound_of_bounded_capped_family
    D hn p hp γ hγ (f+t•h) (hf.add (hh.const_smul t)) G hbase hgrad E N hE hN
    canonicalCappedEpsilon canonicalCappedUpper canonicalCappedEpsilon_pos
    canonicalCappedEpsilon_le_one canonicalCappedUpper_ge_one
    canonicalCappedEpsilon_tendsto_zero canonicalCappedUpper_tendsto_infty
    U htrace hweak henergy hbound

theorem exists_actual_original_uniform_affine_Linfty_gradient_bound {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f h : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    ∃ N : ℝ, 0 < N ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ (u : Space n → ℝ) (g : Space n → Space n),
        IsWeakSolution D.carrier p γ u g →
        SameTrace D.carrier p u (f+t•h) g (gradient (f+t•h)) →
        eLpNormEssSup g (volume.restrict (D.carrier : Set (Space n))) ≤ ENNReal.ofReal N := by
  obtain ⟨N,hN,hBound⟩ :=
    exists_actual_original_uniform_affine_gradient_bound D hn p hp γ hγ f h hf hh
  refine ⟨N,hN,?_⟩
  intro t ht u g hu htrace
  exact eLpNormEssSup_le_of_ae_bound (hBound t ht u g hu htrace)


theorem actual_original_affine_gradient_iSup_Linfty_lt_top {n : ℕ}
    (D : SmoothBoundedDomain n) (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f h : Space n → ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (u : ℝ → Space n → ℝ) (g : ℝ → Space n → Space n)
    (hu : ∀ t : ℝ, |t| ≤ 1 → IsWeakSolution D.carrier p γ (u t) (g t))
    (htrace : ∀ t : ℝ, |t| ≤ 1 →
      SameTrace D.carrier p (u t) (f+t•h) (g t) (gradient (f+t•h))) :
    (⨆ t : {t : ℝ // |t| ≤ 1},
      eLpNormEssSup (g t) (volume.restrict (D.carrier : Set (Space n)))) < ⊤ := by
  obtain ⟨N,_,hBound⟩ :=
    exists_actual_original_uniform_affine_Linfty_gradient_bound D hn p hp γ hγ f h hf hh
  have hSup : (⨆ t : {t : ℝ // |t| ≤ 1},
      eLpNormEssSup (g t.1) (volume.restrict (D.carrier : Set (Space n)))) ≤
        ENNReal.ofReal N := by
    apply iSup_le
    intro t
    exact hBound t.1 t.2 (u t.1) (g t.1) (hu t.1 t.2) (htrace t.1 t.2)
  exact hSup.trans_lt ENNReal.ofReal_lt_top

end WeightedCalderon.Extension
end
