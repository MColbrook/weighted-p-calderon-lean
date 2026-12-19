module
public import ActualFiniteOrderCoordinateJetHolder
public import ActualFiniteHolderGermComposition
public import ActualClosedTangentScalarReading
public import ActualNormalCoordinateImplicit
/-! Actual all-finite-order Holder normal inversion for the SAME gradient on
a genuine relative neighborhood. Actual tangential scalar fields and the
normal flux supply the true top jets; finite-coordinate/product calculus
and a finite smooth IFT germ construct ONE ambient Ck vector reading.
No gradient is asserted outside the original set and no vector field is
integrated there. Reuses independently AI-reviewed project finite
composition, scalar IFT and actual tensor assembly. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 14000000
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem exists_actual_ambient_finite_holder_gradient_reading_of_normal_flux
    (k : ℕ) (normal : Fin n) (S : Set X) (x0 : X) (hx0 : x0 ∈ S)
    (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (w : X → ℝ) (hw : ContDiff ℝ 1 w) (F : X × X → ℝ)
    (hF : ContDiffAt ℝ ∞ F (x0,gradient w x0))
    (hNormal : fderiv ℝ F (x0,gradient w x0)
      (0,EuclideanSpace.single normal 1) ≠ 0)
    (θ : Fin n → X → ℝ) (Z : X → ℝ)
    (hθ : ∀ i,i ≠ normal → ContDiff ℝ k (θ i)) (hZ : ContDiff ℝ k Z)
    (Cθ CZ a : ℝ≥0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hθHolder : ∀ i,i ≠ normal → HolderOnWith Cθ a (iteratedFDeriv ℝ k (θ i)) K)
    (hZHolder : HolderOnWith CZ a (iteratedFDeriv ℝ k Z) K)
    (hTangent : ∀ i,i ≠ normal →
      (θ i) =ᶠ[𝓝[S] x0] fun x => gradient w x i)
    (hFlux : Z =ᶠ[𝓝[S] x0] fun x => F (x,gradient w x)) :
    ∃ (G : X → X) (C : ℝ≥0),ContDiff ℝ k G ∧
      HolderOnWith C a (iteratedFDeriv ℝ k G) K ∧ G =ᶠ[𝓝[S] x0] gradient w := by
  classical
  let T : X → X := fun x => WithLp.toLp 2
    (fun i => if i=normal then gradient w x0 normal else θ i x)
  have hEach : ∀ i,∀ᶠ x in 𝓝[S] x0,i ≠ normal → θ i x=gradient w x i := by
    intro i
    by_cases hi : i=normal
    · exact Filter.Eventually.of_forall (fun x hn => False.elim (hn hi))
    · exact (hTangent i hi).mono (fun x hx _ => hx)
  have hAll : ∀ᶠ x in 𝓝[S] x0,∀ i,i ≠ normal → θ i x=gradient w x i :=
    Filter.eventually_all.mpr hEach
  have hT0 : T x0=gradient w x0 := by
    ext i
    by_cases hi : i=normal
    · simp [T,hi]
    · simpa [T,hi] using (hAll.self_of_nhdsWithin hx0) i hi
  have hTC : ContDiff ℝ k T := by
    apply (contDiff_piLp (p := 2)).mpr
    intro i
    by_cases hi : i=normal
    · simpa [T,hi] using
        (contDiff_const : ContDiff ℝ k (fun _ : X => gradient w x0 normal))
    · simpa [T,hi] using hθ i hi
  have hTCoordinates : ∀ i,HolderOnWith Cθ a (iteratedFDeriv ℝ k (fun x => T x i)) K := by
    intro i
    by_cases hi : i=normal
    · have hEq : (fun x => T x i)=(fun _ : X => gradient w x0 normal) := by
        funext x
        simp [T,hi]
      rw [hEq]
      intro x hx y hy
      cases k with
      | zero => simp [iteratedFDeriv_zero_eq_comp,Function.comp_def]
      | succ r => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]
    · have hEq : (fun x => T x i)=θ i := by
        funext x
        simp [T,hi]
      rw [hEq]
      exact hθHolder i hi
  have hTHolder : HolderOnWith ((n : ℝ≥0)*Cθ) a (iteratedFDeriv ℝ k T) K := by
    simpa using actual_holder_iteratedFDeriv_finite_coordinate_map
      k K T hTC (fun _ => Cθ) a hTCoordinates
  obtain ⟨MI,CI,_,hIH⟩ :=
    exists_actual_Ck_succ_compact_convex_jet_holder_budgets
      k K hK hConv (fun x : X => x) contDiff_id a ha1
  have hIdHolder : HolderOnWith CI a
      (iteratedFDeriv ℝ k (fun x : X => x)) K := hIH k le_rfl
  let param : X → ((X × X) × ℝ) := fun x => ((x,T x),Z x)
  have hParam : ContDiff ℝ k param := (contDiff_id.prodMk hTC).prodMk hZ
  have hParamHolder : HolderOnWith ((CI+(n : ℝ≥0)*Cθ)+CZ) a (iteratedFDeriv ℝ k param) K := by
    have hFirst := actual_holder_iteratedFDeriv_product k K (fun x : X => x) T
      contDiff_id hTC CI ((n : ℝ≥0)*Cθ) a hIdHolder hTHolder
    have hSecond := actual_holder_iteratedFDeriv_product k K (fun x => (x,T x)) Z
      (contDiff_id.prodMk hTC) hZ (CI+(n : ℝ≥0)*Cθ) CZ a hFirst hZHolder
    simpa only [zero_add] using hSecond
  have hParam0 : param x0=((x0,gradient w x0),F (x0,gradient w x0)) := by
    dsimp only [param]
    rw [hT0,hFlux.self_of_nhdsWithin hx0]
  have hz : ContinuousWithinAt (fun x => gradient w x normal) S x0 :=
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) normal).comp
      (actual_gradient_continuous_of_C1 w hw)).continuousAt.continuousWithinAt
  obtain ⟨ψ,hψ,hψSmooth,_,hUnique⟩ :=
    exists_actual_smooth_normal_coordinate_inverse normal F x0 (gradient w x0) hF hNormal
  have hPair : Tendsto (fun x => (param x,gradient w x normal))
      (𝓝[S] x0) (𝓝 (((x0,gradient w x0),F (x0,gradient w x0)),gradient w x0 normal)) := by
    simpa only [hParam0] using hParam.continuous.continuousAt.continuousWithinAt.prodMk_nhds hz
  have hMatch : (fun x => ψ (param x))
      =ᶠ[𝓝[S] x0] fun x => gradient w x normal := by
    filter_upwards [hPair.eventually hUnique,hAll,hFlux] with x hx htx hfx
    apply hx.mp
    change F (x,actualNormalReplacement normal (T x) (gradient w x normal))=Z x
    have hReplacement :
        actualNormalReplacement normal (T x) (gradient w x normal)=gradient w x := by
      ext i
      by_cases hi : i=normal
      · subst i
        simp [actualNormalReplacement]
      · simp [actualNormalReplacement,T,hi,Ne.symm hi,htx i hi]
    rw [hReplacement]
    exact hfx.symm
  have hψFinite : ContDiffAt ℝ (k+1) ψ (param x0) := by
    rw [hParam0]
    exact hψSmooth.of_le (by simp)
  obtain ⟨N,CN,hN,hNHolder,hNGerm⟩ :=
    exists_actual_finite_holder_germ_composition k K hK hConv x0 ψ param hψFinite hParam
      ((CI+(n : ℝ≥0)*Cθ)+CZ) a ha1 hParamHolder
  have hNMatch : N =ᶠ[𝓝[S] x0] fun x => gradient w x normal :=
    (hNGerm.filter_mono nhdsWithin_le_nhds).trans hMatch
  let G : X → X := fun x => WithLp.toLp 2 (fun i => if i=normal then N x else θ i x)
  have hGC : ContDiff ℝ k G := by
    apply (contDiff_piLp (p := 2)).mpr
    intro i
    by_cases hi : i=normal
    · simpa [G,hi] using hN
    · simpa [G,hi] using hθ i hi
  have hGCoordinates : ∀ i,HolderOnWith (Cθ+CN) a (iteratedFDeriv ℝ k (fun x => G x i)) K := by
    intro i
    by_cases hi : i=normal
    · have hEq : (fun x => G x i)=N := by funext x;simp [G,hi]
      rw [hEq]
      exact hNHolder.mono_const (le_add_of_nonneg_left (by positivity))
    · have hEq : (fun x => G x i)=θ i := by funext x;simp [G,hi]
      rw [hEq]
      exact (hθHolder i hi).mono_const (le_add_of_nonneg_right (by positivity))
  refine ⟨G,(n : ℝ≥0)*(Cθ+CN),hGC,
    (by simpa [mul_add] using (actual_holder_iteratedFDeriv_finite_coordinate_map
      k K G hGC (fun _ => Cθ+CN) a hGCoordinates)),?_⟩
  filter_upwards [hNMatch,hAll] with x hn ht
  ext i
  by_cases hi : i=normal
  · subst i
    simpa [G] using hn
  · simpa [G,hi] using ht i hi

end WeightedCalderon.CriticalRegularity
