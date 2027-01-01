import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereFamilyDescent

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open CurrentSphereGeometry CurrentSphereInterpolation

private def flatTime (t : I) : I :=
  ⟨min 1 (max 0 (2*t.val - 1/2)),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private theorem flatTime_zero {t : I} (ht : t.val ≤ 1/4) : flatTime t = 0 := by
  apply Subtype.ext
  change min 1 (max 0 (2*t.val - 1/2)) = 0
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

private theorem flatTime_one {t : I} (ht : 3/4 ≤ t.val) : flatTime t = 1 := by
  apply Subtype.ext
  change min 1 (max 0 (2*t.val - 1/2)) = 1
  exact min_eq_left ((by linarith : (1:ℝ) ≤ 2*t.val-1/2).trans (le_max_right _ _))

private def flatTimeInterp (s t : I) : I :=
  ⟨(1-s.val)*t.val+s.val*(flatTime t).val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1)
      (mul_nonneg s.property.1 (flatTime t).property.1),
    by
      have h := add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr s.property.2) t.property.2)
        (mul_le_of_le_one_right s.property.1 (flatTime t).property.2)
      rwa [sub_add_cancel] at h⟩

private theorem flatTimeInterp_continuous :
    Continuous (fun st : I×I => flatTimeInterp st.1 st.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun st : I×I => (1-st.1.val)*st.2.val+
    st.1.val*min 1 (max 0 (2*st.2.val - 1/2)))
  fun_prop

private theorem flatTimeInterp_start (t : I) : flatTimeInterp 0 t = t := by
  apply Subtype.ext
  simp [flatTimeInterp]

private theorem flatTimeInterp_end (t : I) : flatTimeInterp 1 t = flatTime t := by
  apply Subtype.ext
  simp [flatTimeInterp]

private theorem flatTimeInterp_zero (s : I) : flatTimeInterp s 0 = 0 := by
  have h : flatTime (0 : I) = 0 := flatTime_zero (by norm_num)
  apply Subtype.ext
  simp [flatTimeInterp,h]

private theorem flatTimeInterp_one (s : I) : flatTimeInterp s 1 = 1 := by
  have h : flatTime (1 : I) = 1 := flatTime_one (by norm_num)
  apply Subtype.ext
  simp [flatTimeInterp,h,sub_add_cancel]

private def flatSphereCylinder : C(I×(I×Circle),Sphere2) :=
  suspensionToSphere.comp ⟨fun q => (flatTimeInterp q.1 q.2.1,q.2.2),
    (flatTimeInterp_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd⟩

private theorem flatSphereCylinder_zero (s : I) (z : Circle) :
    flatSphereCylinder (s,(0,z)) = Sphere2.north := by
  exact (suspensionToSphere_eq_north_iff _).mpr (flatTimeInterp_zero s)

private theorem flatSphereCylinder_one (s : I) (z : Circle) :
    flatSphereCylinder (s,(1,z)) = Sphere2.south := by
  exact (suspensionToSphere_eq_south_iff _).mpr (flatTimeInterp_one s)

private def flatSphereFamily : C(I×Sphere2,Sphere2) :=
  cylinderFamilySphereMap flatSphereCylinder Sphere2.north Sphere2.south
    flatSphereCylinder_zero flatSphereCylinder_one

def flatSphereMap : C(Sphere2,Sphere2) :=
  flatSphereFamily.comp ⟨fun p => (1,p),continuous_const.prodMk continuous_id⟩

def flattenSpherePoles : (ContinuousMap.id Sphere2).Homotopy flatSphereMap where
  toFun := flatSphereFamily
  continuous_toFun := flatSphereFamily.continuous
  map_zero_left := by
    intro p
    obtain ⟨⟨t,z⟩,rfl⟩ := suspensionToSphere_surjective p
    change flatSphereFamily (0,suspensionToSphere (t,z)) = suspensionToSphere (t,z)
    unfold flatSphereFamily
    rw [cylinderFamilySphereMap_suspension]
    change suspensionToSphere (flatTimeInterp 0 t,z)=_
    rw [flatTimeInterp_start]
  map_one_left := fun _ => rfl

theorem flattenSpherePoles_north (s : I) :
    flattenSpherePoles (s,Sphere2.north) = Sphere2.north := by
  rw [←(suspensionToSphere_eq_north_iff (0,1)).mpr rfl]
  change flatSphereFamily (s,suspensionToSphere (0,1)) = _
  unfold flatSphereFamily
  rw [cylinderFamilySphereMap_suspension,flatSphereCylinder_zero]
  exact ((suspensionToSphere_eq_north_iff _).mpr rfl).symm

theorem flattenSpherePoles_south (s : I) :
    flattenSpherePoles (s,Sphere2.south) = Sphere2.south := by
  rw [←(suspensionToSphere_eq_south_iff (1,1)).mpr rfl]
  change flatSphereFamily (s,suspensionToSphere (1,1)) = _
  unfold flatSphereFamily
  rw [cylinderFamilySphereMap_suspension,flatSphereCylinder_one]
  exact ((suspensionToSphere_eq_south_iff _).mpr rfl).symm

theorem flatSphereMap_locally_constant_poles :
    ∃ N S : Set Sphere2, IsOpen N ∧ IsOpen S ∧ Sphere2.north ∈ N ∧ Sphere2.south ∈ S ∧
      EqOn flatSphereMap (fun _ => Sphere2.north) N ∧ EqOn flatSphereMap (fun _ => Sphere2.south) S := by
  let HN : Set (I×Circle) := {q | (1:ℝ)/4 ≤ q.1.val}
  let HS : Set (I×Circle) := {q | q.1.val ≤ (3:ℝ)/4}
  have hHN : IsClosed HN := isClosed_Ici.preimage (continuous_subtype_val.comp continuous_fst)
  have hHS : IsClosed HS := isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
  let N := (suspensionToSphere '' HN)ᶜ
  let S := (suspensionToSphere '' HS)ᶜ
  refine ⟨N,S,(hHN.isCompact.image suspensionToSphere.continuous).isClosed.isOpen_compl,
    (hHS.isCompact.image suspensionToSphere.continuous).isClosed.isOpen_compl,?_,?_,?_,?_⟩
  · rintro ⟨q,hq,h⟩
    have ht := (suspensionToSphere_eq_north_iff q).mp h
    change (1:ℝ)/4 ≤ q.1.val at hq
    rw [ht] at hq
    norm_num at hq
  · rintro ⟨q,hq,h⟩
    have ht := (suspensionToSphere_eq_south_iff q).mp h
    change q.1.val ≤ (3:ℝ)/4 at hq
    rw [ht] at hq
    norm_num at hq
  · intro p hp
    obtain ⟨⟨t,z⟩,rfl⟩ := suspensionToSphere_surjective p
    have h : t.val ≤ 1/4 := le_of_lt (not_le.mp (fun ht => hp ⟨(t,z),ht,rfl⟩))
    change flatSphereFamily (1,suspensionToSphere (t,z)) = Sphere2.north
    unfold flatSphereFamily
    rw [cylinderFamilySphereMap_suspension]
    exact (suspensionToSphere_eq_north_iff _).mpr ((flatTimeInterp_end t).trans (flatTime_zero h))
  · intro p hp
    obtain ⟨⟨t,z⟩,rfl⟩ := suspensionToSphere_surjective p
    have h : 3/4 ≤ t.val := le_of_lt (not_le.mp (fun ht => hp ⟨(t,z),ht,rfl⟩))
    change flatSphereFamily (1,suspensionToSphere (t,z)) = Sphere2.south
    unfold flatSphereFamily
    rw [cylinderFamilySphereMap_suspension]
    exact (suspensionToSphere_eq_south_iff _).mpr ((flatTimeInterp_end t).trans (flatTime_one h))

#print axioms flattenSpherePoles
#print axioms flatSphereMap_locally_constant_poles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
