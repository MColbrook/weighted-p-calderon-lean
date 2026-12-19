module

public import NativeTangentialUpperSourceEnergy
public import FirstLogNativeComponentActiveBandBounds

/-! First-log uniform adaptation (Codex AI) of the attributed
source-native tangential upper energy with derived uniform budgets.
The actual positive component level constructs the attained annulus and
all matrix/load bounds. The smooth datum constructs the real H10 test;
the actual own load cancels only on its source core. The positive
constitutive scale then cancels and one outside constant precedes every
epsilon, L, amplitude, source state, component, level and cutoff.
No matrix/load/energy or test certificate is an input. The actual native
row system and displayed local physical amplitude remain explicit.
Codex AI; reuse attributed accepted source tensor,
graph, trace and nonsymmetric energy proofs in the imports. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open PDE.Elliptic.Regularity.Quasilinear SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_source_tangential_upper_caccioppoli {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K V : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K)
    (hKt : K ⊆ E.target) (hV : IsOpen V) (hKV : K ⊆ V)
    (f : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf : ContDiff ℝ ∞ f)
    (J0 J1 : ℝ) (hJ1 : 0≤J1)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ C : ℝ,0 < C ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,(hμ : 0 < μ) → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      EqOn θ.toFun (fun _ => 1) V →
      ∀ W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1 ≤ 2) W ∈
        (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule →
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1))) (CJ : ℝ≥0)
        (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeAllGradientRowSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),l ≠ Fin.last m →
      ∀ k : ℝ,(hka : a*μ ≤ k) →
      ∀ (O : Set (EuclideanSpace ℝ (Fin (m+1)))) (hO : MeasurableSet O),
      domainMeasure (m+1) (HalfSpace.upper (m+1)) O ≠ (⊤ : ENNReal) →
      O ⊆ K →
      ∀ (η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤),
      tsupport η.toFun ⊆ O → (∀ x,0 ≤ η x ∧ η x ≤ 1) →
      ∀ Kη : ℝ,0 ≤ Kη → (∀ x,‖fderiv ℝ η.toFun x‖ ≤ Kη) →
      (∀ y : EuclideanSpace ℝ (Fin m),η.toFun (joinTangentialNormal (y,0)) ≠ 0 →
        PDE.partialDeriv l f (joinTangentialNormal (y,0)) ≤ k) →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        η.toFun x ≠ 0 → nativeFluxOwnLoad Q x=0) →
      let N := partialDerivCLM l (W+H);
      let hk : 0 ≤ k := (mul_pos ha hμ).le.trans hka;
      let T := halfspaceUpperTailState k hk N;
      ‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤ C*
        (Kη^2*(∫ x in O,‖wkpBaseCoordinateCLM T x‖^2
          ∂domainMeasure (m+1) (HalfSpace.upper (m+1)))+
         μ^2*(domainMeasure (m+1) (HalfSpace.upper (m+1))).real
          (O ∩ {x | k < wkpBaseCoordinateCLM N x})) := by
  obtain ⟨α,Λ,M,hα,hΛ,hM,hBand⟩ := exists_first_log_uniform_native_component_active_band_bounds
    E hE hEi K hK hKt J0 J1 hJ1 p B0 a hp ha
  let n : ℝ := (m+1 : ℕ)
  let C1 : ℝ := (16*(n^2*max Λ α)^2+6*α^2)*n
  let C2 : ℝ := 8*n*M^2
  let C : ℝ := (C1+C2+1)/α^2
  have hC1 : 0 ≤ C1 := by dsimp [C1,n];positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2,n];positivity
  have hC : 0 < C := by dsimp [C];positivity
  have hCa : C*α^2=C1+C2+1 := by
    dsimp only [C]
    field_simp [ne_of_gt hα]
  have h1 : C1 ≤ C*α^2 := by rw [hCa];linarith
  have h2 : C2 ≤ C*α^2 := by rw [hCa];linarith
  refine ⟨C,hC,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ hθ W H hW hH J CJ Q S A B GQ GS hsys
    l hl k hka O hO hμO hOK η hηO hη Kη hKη hDη hdatum D P hupper hzero N hk T
  let σ : ℝ := (ε+μ^2)^((p-2)/2)
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  have hbnd := hBand b hb hbc hlog μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS hsys.1.1
    l O hOK hupper
  have hEll : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
      k < wkpBaseCoordinateCLM N x → ∀ ξ : Fin (m+1) → ℝ,
      (α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i := by
    filter_upwards [hbnd] with x hx hy hu
    exact (hx hy (hka.trans_lt hu)).1
  have hA : ∀ i j,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
      k < wkpBaseCoordinateCLM N x → ‖A i j x‖ ≤ Λ*σ := by
    intro i j
    filter_upwards [hbnd] with x hx hy hu
    exact (hx hy (hka.trans_lt hu)).2.1 i j
  have hG : ∀ i,∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
      k < wkpBaseCoordinateCLM N x → ‖GQ i l x‖ ≤ (M*μ)*σ*(0+1) := by
    intro i
    filter_upwards [hbnd] with x hx hy hu
    exact ((hx hy (hka.trans_lt hu)).2.2 i).trans_eq (by ring)
  have he := native_tangential_upper_source_relative_caccioppoli
    W H hW f hf hH l hl η θ k hk
    (fun y hy => hθ (hKV (hOK (hηO (subset_tsupport η.toFun hy)))))
    hdatum Q A (fun i => GQ i l) (fun i => hsys.2 i l) hzero
    O hO hμO α Λ σ (M*μ) 0 hα hΛ hσ (mul_nonneg hM.le hμ.le) le_rfl
    hEll hA hG hη hηO Kη hKη hDη
  let I : ℝ := ∫ x in O,‖wkpBaseCoordinateCLM T x‖^2
    ∂domainMeasure (m+1) (HalfSpace.upper (m+1))
  let e : ℝ := (domainMeasure (m+1) (HalfSpace.upper (m+1))).real
    (O ∩ {x | k < wkpBaseCoordinateCLM N x})
  have hI : 0 ≤ Kη^2*I := mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))
  have he0 : 0 ≤ μ^2*e := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hh : α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      C1*(Kη^2*I)+C2*(μ^2*e) := by
    convert! he using 1 <;> dsimp only [C1,C2,n,I,e,T,N] <;>
      norm_num only [Nat.cast_add,Nat.cast_one] <;> ring
  have hbound : α^2*‖wkpGradientCLM (cutoffCLM η T)‖^2 ≤
      α^2*(C*(Kη^2*I+μ^2*e)) := calc
    _ ≤ C1*(Kη^2*I)+C2*(μ^2*e) := hh
    _ ≤ (C*α^2)*(Kη^2*I)+(C*α^2)*(μ^2*e) :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hI) (mul_le_mul_of_nonneg_right h2 he0)
    _ = _ := by ring
  exact le_of_mul_le_mul_left hbound (sq_pos_of_pos hα)

end WeightedCalderon.CriticalRegularity
