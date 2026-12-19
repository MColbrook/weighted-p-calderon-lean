/-
The coordinate multilinear bound and cutoff/interior-word proof below adapt
Proof/CalderonN/ClassicalInteriorJets.lean from OpenAICalderon,
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause,
Copyright (c) 2026 Catalin I. Carstea and Lauri Oksanen.
The adapted operator is the actual DJ tensor; no metric reduction or
restriction to dimensions greater than two is used.
-/
module

public import LinearizedClassicalEquation
public import LinearizedMetricOperator
public import LocalSobolevPointBound
public import Proof.CalderonN.ClassicalInteriorJets
public import Proof.CalderonN.InteriorPointwise
public import Proof.CalderonN.EllipticCalculus
public import Proof.CalderonN.ProductDerivativeWords
public import Proof.CalderonN.CrossTensor
public import Proof.CalderonN.Coordinates

/-! All-order compact interior jet estimates in the actual original L2
value norm for actual homogeneous linearized-tensor states. The constant
is selected before all states and representatives. Only actual fixed
smooth positive/noncritical coefficient functions are inputs; compactness
and the proved divergence-form energy estimates supply the constants.
The result includes dimension two. New tensor identification/assembly:
Codex AI; scalar conductivity identities reused from
Codex AI. -/

@[expose] public section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.LinearizedLocal

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open CalderonN CalderonN.Elliptic
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ} [NeZero n]

 theorem divergenceOperator_congr_germs
    (A B : Fin n → Fin n → Space n → ℝ) (f g : Space n → ℝ) (x : Space n)
    (hA : ∀ i j, A i j =ᶠ[𝓝 x] B i j) (hf : f =ᶠ[𝓝 x] g) :
    Lop A f x = Lop B g x := by
  have hd (j : Fin n) : pd j f =ᶠ[𝓝 x] pd j g := by
    filter_upwards [hf.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (axis j)) hy
  unfold Lop
  apply Finset.sum_congr rfl
  intro i hi
  apply pd_congr_of_eventuallyEq _ i
  filter_upwards [Filter.eventually_all.mpr (hA i),Filter.eventually_all.mpr hd] with y hy hz
  exact Finset.sum_congr rfl (fun j _ => by rw [hy j,hz j])

 private theorem tensor_norm_multilinear_le_sum_coordinate {k : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space n) ℝ)
    (C : (Fin k → Fin n) → ℝ) (hC : ∀ q, 0 ≤ C q)
    (hF : ∀ q, |F (fun j => axis (q j))| ≤ C q) :
    ‖F‖ ≤ ∑ q, C q := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun q _ => hC q)
  intro v
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  let t (q : Fin k → Fin n) := ∏ j, B.repr (v j) (q j)
  have hv : v = fun j => ∑ i, B.repr (v j) i • B i :=
    funext fun j => (B.sum_repr (v j)).symm
  have hE : F v = ∑ q : Fin k → Fin n, t q * F (fun j => axis (q j)) := by
    rw [hv,F.map_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [F.map_smul_univ,smul_eq_mul]
    simp only [t,B,EuclideanSpace.basisFun_apply,axis]
  have hT (q : Fin k → Fin n) : |t q| ≤ ∏ j, ‖v j‖ := by
    unfold t
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg ((B.repr (v j)) (q j))) (fun j _ => ?_)
    rw [show B.repr (v j) (q j) = (v j) (q j) from rfl,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  rw [Real.norm_eq_abs,hE,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul,mul_comm (C q)]
  exact mul_le_mul (hT q) (hF q) (abs_nonneg _) (Finset.prod_nonneg fun j _ => norm_nonneg _)

 private theorem tensor_directionalWord_map_axis (w : List (Fin n)) (f : Space n → ℝ) :
    directionalWord (w.map axis) f = wordDeriv w f := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons,directionalWord,wordDeriv,ih]; rfl

 theorem exists_linearized_interior_jet_bound
    (V : Set (Space n)) (hV : IsOpen V) (p : ℝ) (hp : 1 < p)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a V)
    (hγpos : ∀ x ∈ V, 0 < γ x) (hne : ∀ x ∈ V, a x ≠ 0)
    (K : Set (Space n)) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : H¹(V)) (f : Space n → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f V →
      (wkpBaseCoordinateCLM u : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V] f →
      (∀ φ : TestFunctionOn n V,
        (∫ x, ⟪fluxDerivative p (γ x) (a x) (wkpGradientCLM u x),
          gradient φ.1.toFun x⟫_ℝ ∂SobolevSpace.domainMeasure n V) = 0) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ B * ‖wkpBaseCoordinateCLM u‖ := by
  obtain ⟨W,hW,hKW,hWV,hWc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨ζ,hζ,_hζc,hζV,hζW⟩ := exists_plateau_cutoff hV hWc hWV
  let A (i j : Fin n) (x : Space n) := ζ x * coefficient p γ a i j x
  have hA (i j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (A i j) :=
    contDiff_cutoff_product V hV ζ (coefficient p γ a i j) hζ hζV
      (coefficient_contDiffOn V hV p γ a hγ ha hne i j)
  have hζOne (x : Space n) (hx : x ∈ W) : ζ =ᶠ[𝓝 x] fun _ => 1 :=
    hζW x (subset_closure hx)
  have hpos (x : Space n) (hx : x ∈ W) : Matrix.PosDef (fun i j => A i j x) := by
    have hxV := hWV (subset_closure hx)
    simpa only [ConductivityMetric.linearizedConductivity,A,(hζOne x hx).eq_of_nhds,one_mul] using!
      ConductivityMetric.linearizedConductivity_posDef p hp γ a x (hγpos x hxV) (hne x hxV)
  choose B hB hbound using (fun q : Fin k → Fin n =>
    exists_interior_word_point_bound hW hK hKW A hA hpos (List.ofFn q))
  refine ⟨∑ q, B q,Finset.sum_nonneg fun q _ => hB q,?_⟩
  intro u f hf hrep htest x hx
  let F : Space n → ℝ := fun y => ζ y * f y
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_cutoff_product V hV ζ f hζ hζV hf
  have hFeq (y : Space n) (hy : y ∈ W) : F =ᶠ[𝓝 y] f :=
    (hζOne y hy).mono fun z hz => by simp only [F,hz,one_mul]
  have hAeq (y : Space n) (hy : y ∈ W) (i j : Fin n) :
      A i j =ᶠ[𝓝 y] coefficient p γ a i j :=
    (hζOne y hy).mono fun z hz => by simp only [A,hz,one_mul]
  have hPDEf := classical_linearized_divergence_eq_zero_of_tested_tensor
    V hV p γ a hγ ha hne u f hf hrep.symm htest
  have hPDE (y : Space n) (hy : y ∈ W) : Lop A F y = 0 := by
    rw [divergenceOperator_congr_germs A (coefficient p γ a) F f y (hAeq y hy) (hFeq y hy)]
    change ConductivityMetric.conductivityDivergence
      (ConductivityMetric.linearizedConductivity p γ a) f y = 0
    rw [ConductivityMetric.conductivityDivergence_linearized]
    exact hPDEf y (hWV (subset_closure hy))
  have hIntV : IntegrableOn (fun y => f y^2) V :=
    (Lp.memLp (wkpBaseCoordinateCLM u)).integrable_sq.congr
      (hrep.mono fun _ hy => congrArg (fun z : ℝ => z^2) hy)
  have hIntW : IntegrableOn (fun y => F y^2) W :=
    (hIntV.mono_set (subset_closure.trans hWV)).congr_fun
      (fun y hy => by rw [(hFeq y hy).eq_of_nhds]) hW.measurableSet
  have hInt : (∫ y in W, F y^2) ≤ ‖wkpBaseCoordinateCLM u‖^2 := by
    calc
      _ = ∫ y in W, f y^2 := setIntegral_congr_fun hW.measurableSet
        (fun y hy => by rw [(hFeq y hy).eq_of_nhds])
      _ ≤ ∫ y in V, f y^2 := setIntegral_mono_set hIntV (ae_of_all _ fun _ => sq_nonneg _)
        (subset_closure.trans hWV).eventuallyLE
      _ = ∫ y in V, (wkpBaseCoordinateCLM u y)^2 :=
        integral_congr_ae (hrep.symm.mono fun _ hy => congrArg (fun z : ℝ => z^2) hy)
      _ = ‖wkpBaseCoordinateCLM u‖^2 := LocalMetricExtension.integral_sq_eq_norm_sq _
  have hFjet := (hFeq x (hKW hx)).iteratedFDeriv (𝕜 := ℝ) k
  rw [← hFjet.eq_of_nhds,Finset.sum_mul]
  apply tensor_norm_multilinear_le_sum_coordinate _ (fun q => B q * ‖wkpBaseCoordinateCLM u‖)
    (fun q => mul_nonneg (hB q) (norm_nonneg _))
  intro q
  rw [← directionalWord_ofFn_eq_iteratedFDeriv hF]
  change |directionalWord (List.ofFn (axis ∘ q)) F x| ≤ _
  rw [← List.map_ofFn,tensor_directionalWord_map_axis]
  have hroot := Real.sqrt_le_sqrt hInt
  rw [Real.sqrt_sq (norm_nonneg _)] at hroot
  exact (hbound q F hF hPDE hIntW x hx).trans
    (mul_le_mul_of_nonneg_left hroot (hB q))

end WeightedCalderon.LinearizedLocal

end
