module
public import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-! A true finite-coordinate tail bound for Lipschitz maps vanishing on a cube.
The Euclidean cube projection is constructed explicitly. Its actual distance
is bounded by the sum of both signed component tails. This will give native
H10 admissibility for genuine H1 nonlinear gradient tests once their actual
signed component tails are proved to have zero trace. No PDE or continuity
conclusion is assumed here. Reuse PDEAtlas Team Apache-2.0 Euclidean norm
and coordinate identities; new assembly Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

 def nativeCubeClip {n : ℕ} (K : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => min K (max (-K) (q i)))

 theorem nativeCubeClip_abs_le {n : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |nativeCubeClip K q i| ≤ K := by
  change |min K (max (-K) (q i))| ≤ K
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

 theorem native_cube_scalar_distance (K t : ℝ) (hK : 0 ≤ K) :
    |t-min K (max (-K) t)|=max (t-K) 0+max (-t-K) 0 := by
  by_cases hhi : K ≤ t
  · have hlow : -K ≤ t := by linarith
    have hpos : 0 ≤ t-K := sub_nonneg.mpr hhi
    have hneg : -t-K ≤ 0 := by linarith
    simp only [max_eq_right hlow,min_eq_left hhi,abs_of_nonneg hpos,
      max_eq_left hpos,max_eq_right hneg,add_zero]
  · by_cases hlo : t ≤ -K
    · have hkk : -K ≤ K := by linarith
      have hpos : t-K ≤ 0 := by linarith
      have hneg : 0 ≤ -t-K := by linarith
      have htn : t-(-K) ≤ 0 := by linarith
      simp only [max_eq_left hlo,min_eq_right hkk,abs_of_nonpos htn,
        max_eq_right hpos,max_eq_left hneg,zero_add]
      ring
    · have hlt : -K ≤ t := le_of_lt (lt_of_not_ge hlo)
      have htk : t ≤ K := le_of_lt (lt_of_not_ge hhi)
      have hpos : t-K ≤ 0 := sub_nonpos.mpr htk
      have hneg : -t-K ≤ 0 := by linarith
      simp only [max_eq_right hlt,min_eq_right htk,sub_self,abs_zero,
        max_eq_right hpos,max_eq_right hneg,add_zero]

 theorem native_cube_distance_le_signed_tails {n : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (q : EuclideanSpace ℝ (Fin n)) :
    ‖q-nativeCubeClip K q‖ ≤ ∑ i : Fin n,(max (q i-K) 0+max (-q i-K) 0) := by
  calc
    ‖q-nativeCubeClip K q‖ ≤ ∑ i : Fin n,|(q-nativeCubeClip K q) i| :=
      EuclideanSpace.norm_le_sum_abs _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact native_cube_scalar_distance K (q i) hK

 theorem cube_vanishing_lipschitz_signed_tail_bound {n : ℕ}
    (K : ℝ) (hK : 0 ≤ K) (C : ℝ≥0)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : LipschitzWith C J)
    (hzero : ∀ q : EuclideanSpace ℝ (Fin n),(∀ i,|q i| ≤ K) → J q=0)
    (q : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |J q j| ≤ (C : ℝ)*(∑ i : Fin n,(max (q i-K) 0+max (-q i-K) 0)) := by
  have hz : J (nativeCubeClip K q)=0 := hzero _ (nativeCubeClip_abs_le K hK q)
  have hnorm : ‖J q‖ ≤ (C : ℝ)*‖q-nativeCubeClip K q‖ := by
    simpa only [hz,sub_zero] using hJ.norm_sub_le q (nativeCubeClip K q)
  exact (EuclideanSpace.abs_apply_le_norm (J q) j).trans
    (hnorm.trans (mul_le_mul_of_nonneg_left (native_cube_distance_le_signed_tails K hK q) C.coe_nonneg))

end WeightedCalderon.Extension
