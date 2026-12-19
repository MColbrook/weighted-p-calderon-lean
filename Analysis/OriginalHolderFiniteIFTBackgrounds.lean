module
public import OriginalHolderDirichletParameterBranchConstruction
public import OriginalHolderParameterBranchRepresentative
public import ActualFiniteIFTNeighborhoodCover
/-! Literal source-only parameter-IFT finite cover, with SAME selected
noncritical seeds, fixed data, actual IFT neighborhoods and attained
original gradient minima. K is NONEMPTY and compact in the FULL
C1alpha norm. Every seed, branch and inverse is constructed internally.
The returned c is exactly HALF the attained finite minimum. No caller
seed/solver/equicontinuity/regularity certificate is input. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set MeasureTheory
open WeightedCalderon.WeakProblem
open scoped ContDiff Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_finite_noncritical_data_of_actual_parameter_IFT
    (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (alpha : NNReal) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (p : ℝ) (hp : 1 < p)
    (K : Set (OriginalHolder1 D (alpha : ℝ))) (hK : IsCompact K) (hKne : K.Nonempty)
    (hWeights : ∀ c∈K,∃ gamma : E → ℝ,
      SmoothPositiveWeight D.carrier gamma ∧
      ∀ x : closure (D.carrier : Set E),
        holderScalarValue _ c.val.1 x=gamma x) :
    ∃ (N : ℕ) (center : Fin N → K) (gamma0 : Fin N → E → ℝ)
      (V : Fin N → TopologicalSpace.Opens E)
      (u0 f : Fin N → E → ℝ) (margin : Fin N → ℝ) (c : ℝ),
      1 ≤ N ∧ 0 < c ∧
      (∀ i : Fin N,
        SmoothPositiveWeight D.carrier (gamma0 i) ∧
        (∀ x : closure (D.carrier : Set E),
          holderScalarValue _ (center i : OriginalHolder1 D (alpha : ℝ)).val.1 x=gamma0 i x) ∧
        ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
        closure (D.carrier : Set E)⊆(V i : Set E) ∧
        ContDiffOn ℝ ∞ (u0 i) (V i : Set E) ∧
        (∀ x∈V i,0 < ‖gradient (u0 i) x‖) ∧
        EqOn (f i) (u0 i) (closure (D.carrier : Set E)) ∧
        IsWeakSolution D.carrier p (gamma0 i) (u0 i) (gradient (u0 i)) ∧
        SameTrace D.carrier p (u0 i) (f i) (gradient (u0 i)) (gradient (f i)) ∧
        (∀ x∈V i,(∑ j : Fin (m+1),PDE.partialDeriv j
          (fun y => gamma0 i y*‖gradient (u0 i) y‖^(p-2)*gradient (u0 i) y j) x)=0) ∧
        0 < margin i ∧
        ∃ x0 : E,x0∈closure (D.carrier : Set E) ∧
          ‖gradient (u0 i) x0‖=margin i ∧
          ∀ x∈closure (D.carrier : Set E),margin i≤‖gradient (u0 i) x‖) ∧
      (∃ i0 : Fin N,c=margin i0/2 ∧ ∀ i : Fin N,margin i0 ≤ margin i) ∧
      ∀ d∈K,∀ gamma : E → ℝ,
        (∀ x : closure (D.carrier : Set E),
          holderScalarValue _ d.val.1 x=gamma x) →
        ∃ (i : Fin N) (F : E → ℝ),
          ContDiff ℝ 2 F ∧ HasCompactSupport F ∧
          EqOn F (f i) (frontier (D.carrier : Set E)) ∧
          IsWeakSolution D.carrier p gamma F (gradient F) ∧
          SameTrace D.carrier p F (f i) (gradient F) (gradient (f i)) ∧
          (∀ x∈closure (D.carrier : Set E),c≤‖gradient F x‖) ∧
          ∀ (v : E → ℝ) (h : E → E),
            IsWeakSolution D.carrier p gamma v h →
            SameTrace D.carrier p v (f i) h (gradient (f i)) →
            v=ᵐ[domainMeasure D.carrier] F ∧ h=ᵐ[domainMeasure D.carrier] gradient F := by
  classical
  let gamma0 (x : K) : E → ℝ := Classical.choose (hWeights x x.property)
  have hGamma0 (x : K) := Classical.choose_spec (hWeights x x.property)
  have hNC (x : K) := Nonlinear.exists_smooth_noncritical_Dirichlet_datum
    D hn p hp (gamma0 x) (hGamma0 x).1
  let f0 (x : K) : E → ℝ := Classical.choose (hNC x)
  let w0 (x : K) : E → ℝ := Classical.choose (Classical.choose_spec (hNC x))
  let V0 (x : K) : TopologicalSpace.Opens E :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hNC x)))
  have hNCData (x : K) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hNC x)))
  have hGradClosed (x : K) : ContinuousOn (gradient (w0 x)) (closure (D.carrier : Set E)) :=
    (NonlinearRegularity.gradient_contDiffOn_infty (V0 x : Set E) (V0 x).isOpen
      (w0 x) (hNCData x).2.2.2.2.2.2.2.1).continuousOn.mono
        (hNCData x).2.2.2.2.2.2.1
  have hNZ (x : K) : ∀ y∈closure (D.carrier : Set E),gradient (w0 x) y≠0 :=
    fun y hy => norm_pos_iff.mp
      ((hNCData x).2.2.2.2.2.2.2.2.1 y ((hNCData x).2.2.2.2.2.2.1 hy))
  have hBranches (x : K) := exists_original_holder_parameter_branch
    D hn alpha halpha0 halpha1 p hp (gamma0 x) (hGamma0 x).1
    (f0 x) (hNCData x).1 (w0 x) (gradient (w0 x))
    (hNCData x).2.2.2.1 (hNCData x).2.2.2.2.1 (hGradClosed x) (hNZ x)
  let B (x : K) := Classical.choose (hBranches x)
  let Gamma (x : K) := Classical.choose (Classical.choose_spec (hBranches x))
  let margin (x : K) := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (hBranches x)))
  let S (x : K) := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hBranches x))))
  let W (x : K) := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hBranches x)))))
  have hBranch (x : K) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (hBranches x)))))
  have hm (x : K) : 0 < margin x := (hBranch x).2.1
  have hOpen (x : K) : IsOpen (W x) := (hBranch x).2.2.2.2.1
  have hCenterEq (x : K) : (B x).coefficient=(x : OriginalHolder1 D (alpha : ℝ)) :=
    originalHolder1_eq_of_closed_scalar_values D (alpha : ℝ) (B x).coefficient x
      (fun y => ((B x).coefficient_value y).trans ((hGamma0 x).2 y).symm)
  have hCenter (x : K) : (x : OriginalHolder1 D (alpha : ℝ))∈W x :=
    hCenterEq x ▸ (hBranch x).2.2.2.2.2.1
  obtain ⟨N,center,c,hN,hc,hMinimum,hCover⟩ :=
    CompactBackground.exists_indexed_open_cover_with_attained_half_minimum
      K hK hKne W hOpen hCenter margin hm
  refine ⟨N,center,(fun i => gamma0 (center i)),(fun i => V0 (center i)),
    (fun i => w0 (center i)),(fun i => f0 (center i)),(fun i => margin (center i)),c,
    hN,hc,?_,hMinimum,?_⟩
  · intro i
    let x := center i
    have hs := hNCData x
    refine ⟨(hGamma0 x).1,(hGamma0 x).2,hs.1,hs.2.1,hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.1,
      hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.2.1,hm x,?_⟩
    have hMin := (hBranch x).2.2.1
    let y0 := Classical.choose hMin
    have hy0 := Classical.choose_spec hMin
    refine ⟨y0,hy0.1,?_,?_⟩
    · exact (congrArg norm ((B x).actual_gradient hy0.1)).symm.trans hy0.2.1
    · intro y hy
      exact (hy0.2.2 y hy).trans_eq (congrArg norm ((B x).actual_gradient hy))
  · intro d hd gamma hRead
    obtain ⟨i,hi,hFloor⟩ := hCover d hd
    let x := center i
    have hSolution := actual_original_IFT_branch_solution_for_same_coefficient_class
      D (alpha : ℝ) p (gamma0 x) (f0 x) (w0 x) (gradient (w0 x))
      (B x) (Gamma x) (margin x) (S x) (W x) (hBranch x) d hi gamma hRead
    let F := Classical.choose hSolution
    have hData := Classical.choose_spec hSolution
    exact ⟨i,F,hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.1,hData.2.2.2.2.1,
      (fun y hy => hFloor.trans (hData.2.2.2.2.2.1 y hy)),hData.2.2.2.2.2.2⟩

end WeightedCalderon.HolderBanach
end
