module
public import ActualClosedCoordinateJetC1Extension
/-! Every actual closed Holder first jet has a CONSTRUCTED compact ambient
C1 scalar. Conversely a compact C1 scalar belongs to every prescribed big
C0alpha carrier for 0<=alpha<=1, including all lower-jet readings needed
for equivalent classical Holder norms. Codex AI; Mathlib compact-C1 MVT. -/
@[expose] public noncomputable section
namespace WeightedCalderon.HolderBanach
open Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem exists_holderScalar_of_compact_C1
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set V) (a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (F : V → ℝ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∃ f : HolderScalar S a,∀ x : S,holderScalarValue S f x=F x := by
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hFc hF (by norm_num)
  obtain ⟨M0,hM0⟩ := hFc.exists_bound_of_continuous hF.continuous
  let M := max M0 0
  have hM : 0≤M := le_max_right _ _
  have hBound (x : V) : ‖F x‖≤M := (hM0 x).trans (le_max_left _ _)
  have hDiff (x y : S) :
      ‖F x-F y‖≤((C : ℝ)+2*M)*(dist x y)^a := by
    have hd : 0≤(dist x y)^a := Real.rpow_nonneg dist_nonneg a
    by_cases hxy : dist x y≤1
    · have hpow : dist x y≤(dist x y)^a :=
        Real.self_le_rpow_of_le_one dist_nonneg hxy ha1
      have hLip : ‖F x-F y‖≤(C : ℝ)*dist x y := by
        simpa only [dist_eq_norm,Subtype.dist_eq] using hC.dist_le_mul x y
      exact hLip.trans ((mul_le_mul_of_nonneg_left hpow C.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by linarith) hd))
    · have hpow : 1≤(dist x y)^a := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) ha0
      calc
        ‖F x-F y‖ ≤ ‖F x‖+‖F y‖ := norm_sub_le _ _
        _ ≤ M+M := add_le_add (hBound x) (hBound y)
        _ ≤ ((C : ℝ)+2*M)*1 := by linarith [C.coe_nonneg]
        _ ≤ ((C : ℝ)+2*M)*(dist x y)^a :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  let f0 := holder0OfBounds S ℝ a (fun x : S => F x)
    (hF.continuous.comp continuous_subtype_val) M ((C : ℝ)+2*M) hM
    (by positivity) (fun x => hBound x) hDiff
  exact ⟨holderScalarOfHolder0 S f0,fun _ => rfl⟩

theorem fullHolder1_exists_actual_compact_C1_scalar
    {n : ℕ} [Fact (0<n)] {U : Set (EuclideanSpace ℝ (Fin n))}
    [hU : SobolevSpace.Boundary.C1ExtensionAtlas n U]
    (r : EuclideanSpace ℝ (Fin n) → closure U)
    (hR : ∀ x∈U,(r x : EuclideanSpace ℝ (Fin n))=x)
    (a : ℝ) (f : FullHolder1 (closure U) n r U hU.isOpen a) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      (∀ x : closure U,F x=holderScalarValue (closure U) f.val.1 x) ∧
      (∀ x : closure U,fderiv ℝ F x=
        ∑ i : Fin n,holderScalarValue (closure U) (f.val.2 i) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
  let f0 : C(closure U,ℝ) :=
    ⟨holderScalarValue (closure U) f.val.1,f.val.1.val.1.continuous⟩
  let q : Fin n → C(closure U,ℝ) := fun i =>
    ⟨holderScalarValue (closure U) (f.val.2 i),(f.val.2 i).val.1.continuous⟩
  exact exists_actual_C1_extension_of_closed_coordinate_jet r hR f0 q
    (fun x hx => fullHolder1_hasFDerivAt (closure U) n r U hU.isOpen a f hx)

end WeightedCalderon.HolderBanach
end
