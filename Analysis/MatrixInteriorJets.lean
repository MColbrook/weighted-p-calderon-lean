/-
The coordinate multilinear norm proof and word/cutoff estimate adapt
Proof/CalderonN/ClassicalInteriorJets.lean, OpenAICalderon commit
606ebcb3305a1780744151f8455e6ab81243e8fc, BSD-3-Clause and bundled notices,
Copyright (c) 2026 Catalin I. Carstea and Lauri Oksanen. The two private
coordinate lemmas are reused verbatim up to their names from the earlier
accepted LinearizedInteriorJets adaptation. This generic matrix theorem
requires actual smooth SPD coefficients and an actual homogeneous equation.
No point/jet estimate, Green kernel or smooth-reading certificate is supplied.
New generic assembly: Codex AI.
-/
module

public import LinearizedInteriorJets

@[expose] public section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WeightedCalderon.DistributionRegularity

open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.LinearizedLocal
open CalderonN CalderonN.Elliptic
open scoped InnerProductSpace ENNReal Sobolev Topology ContDiff

variable {n : ℕ} [NeZero n]
 private theorem matrix_norm_multilinear_le_sum_coordinate {k : ℕ}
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

 private theorem matrix_directionalWord_map_axis (w : List (Fin n)) (f : Space n → ℝ) :
    directionalWord (w.map axis) f = wordDeriv w f := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.map_cons,directionalWord,wordDeriv,ih]; rfl

 theorem exists_matrix_interior_jet_bound
    (V : Set (Space n)) (hV : IsOpen V)
    (a : Fin n → Fin n → Space n → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) V)
    (hpos : ∀ x ∈ V, Matrix.PosDef (fun i j => a i j x))
    (K : Set (Space n)) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : DerivLp n 2 V) (f : Space n → ℝ),
      ContDiffOn ℝ ∞ f V →
      (g : Space n → ℝ) =ᵐ[SobolevSpace.domainMeasure n V] f →
      (∀ x ∈ V, Lop a f x = 0) →
      ∀ x ∈ K, ‖iteratedFDeriv ℝ k f x‖ ≤ B * ‖g‖ := by
  obtain ⟨W,hW,hKW,hWV,hWc⟩ :=
    exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨ζ,hζ,_hζc,hζV,hζW⟩ := exists_plateau_cutoff hV hWc hWV
  let A (i j : Fin n) (x : Space n) := ζ x * a i j x
  have hA (i j : Fin n) : ContDiff ℝ ∞ (A i j) :=
    contDiff_cutoff_product V hV ζ (a i j) hζ hζV (ha i j)
  have hζOne (x : Space n) (hx : x ∈ W) : ζ =ᶠ[𝓝 x] fun _ => 1 :=
    hζW x (subset_closure hx)
  have hApos (x : Space n) (hx : x ∈ W) :
      Matrix.PosDef (fun i j => A i j x) := by
    simpa only [A,(hζOne x hx).eq_of_nhds,one_mul] using
      hpos x (hWV (subset_closure hx))
  choose B hB hbound using (fun q : Fin k → Fin n =>
    exists_interior_word_point_bound hW hK hKW A hA hApos (List.ofFn q))
  refine ⟨∑ q, B q,Finset.sum_nonneg fun q _ => hB q,?_⟩
  intro g f hf hrep hPDEf x hx
  let F : Space n → ℝ := fun y => ζ y * f y
  have hF : ContDiff ℝ ∞ F := contDiff_cutoff_product V hV ζ f hζ hζV hf
  have hFeq (y : Space n) (hy : y ∈ W) : F =ᶠ[𝓝 y] f :=
    (hζOne y hy).mono fun z hz => by simp only [F,hz,one_mul]
  have hAeq (y : Space n) (hy : y ∈ W) (i j : Fin n) :
      A i j =ᶠ[𝓝 y] a i j :=
    (hζOne y hy).mono fun z hz => by simp only [A,hz,one_mul]
  have hPDE (y : Space n) (hy : y ∈ W) : Lop A F y = 0 := by
    rw [divergenceOperator_congr_germs A a F f y (hAeq y hy) (hFeq y hy)]
    exact hPDEf y (hWV (subset_closure hy))
  have hIntV : IntegrableOn (fun y => f y^2) V :=
    (Lp.memLp g).integrable_sq.congr
      (hrep.mono fun _ hy => congrArg (fun z : ℝ => z^2) hy)
  have hIntW : IntegrableOn (fun y => F y^2) W :=
    (hIntV.mono_set (subset_closure.trans hWV)).congr_fun
      (fun y hy => by rw [(hFeq y hy).eq_of_nhds]) hW.measurableSet
  have hInt : (∫ y in W, F y^2) ≤ ‖g‖^2 := by
    calc
      _ = ∫ y in W, f y^2 := setIntegral_congr_fun hW.measurableSet
        (fun y hy => by rw [(hFeq y hy).eq_of_nhds])
      _ ≤ ∫ y in V, f y^2 := setIntegral_mono_set hIntV
        (ae_of_all _ fun _ => sq_nonneg _) (subset_closure.trans hWV).eventuallyLE
      _ = ∫ y in V, (g y)^2 :=
        integral_congr_ae (hrep.symm.mono fun _ hy => congrArg (fun z : ℝ => z^2) hy)
      _ = ‖g‖^2 := LocalMetricExtension.integral_sq_eq_norm_sq _
  have hFjet := (hFeq x (hKW hx)).iteratedFDeriv (𝕜 := ℝ) k
  rw [← hFjet.eq_of_nhds,Finset.sum_mul]
  apply matrix_norm_multilinear_le_sum_coordinate _ (fun q => B q * ‖g‖)
    (fun q => mul_nonneg (hB q) (norm_nonneg _))
  intro q
  rw [← directionalWord_ofFn_eq_iteratedFDeriv hF]
  change |directionalWord (List.ofFn (axis ∘ q)) F x| ≤ _
  rw [← List.map_ofFn,matrix_directionalWord_map_axis]
  have hroot := Real.sqrt_le_sqrt hInt
  rw [Real.sqrt_sq (norm_nonneg _)] at hroot
  exact (hbound q F hF hPDE hIntW x hx).trans
    (mul_le_mul_of_nonneg_left hroot (hB q))


end WeightedCalderon.DistributionRegularity
end
