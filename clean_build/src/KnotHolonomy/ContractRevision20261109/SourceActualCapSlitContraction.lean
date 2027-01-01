import KnotHolonomy.ContractRevision20261109.SourceActualCapRadialCurtain

/-! The SAME actual slit complement is explicitly contracted in the SAME
four-ball. The inclusion into the actual cap complement is pointwise the
identity and its range is open. No cyclic-cover or homology result follows
without the later actual gluing/Mayer-Vietoris construction. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold Metric
open scoped Topology Manifold ContDiff InnerProductSpace unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSlitContraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapRadialCurtain
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev SourceCapSlit := {q : E4 // q ∈ sourceCurtainComplementSet x d}

def sourceCapSlitOrigin : SourceCapSlit x d := ⟨0,sourceCurtainComplement_zero x d⟩

def sourceCapSlitInclusion : C(SourceCapSlit x d, SourceCapComplement x d) where
  toFun q := ⟨⟨q.val,q.property.1⟩,
    fun h => q.property.2 (sourceCapDivisor_subset_curtain x d h)⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem sourceCapSlitInclusion_value (q : SourceCapSlit x d) :
    ((sourceCapSlitInclusion x d q).val : E4)=q.val := rfl

theorem sourceCapSlitInclusion_injective : Injective (sourceCapSlitInclusion x d) := by
  intro q r h
  exact Subtype.ext (congrArg (fun v : SourceCapComplement x d => (v.val:E4)) h)

theorem sourceCapSlitInclusion_range :
    range (sourceCapSlitInclusion x d) =
      {q : SourceCapComplement x d | (q.val:E4) ∉ sourceRadialCurtain x d} := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact z.property.2
  · intro h
    exact ⟨⟨(q.val:E4),⟨q.val.property,h⟩⟩,rfl⟩

theorem sourceCapSlitInclusion_range_open : IsOpen (range (sourceCapSlitInclusion x d)) := by
  rw [sourceCapSlitInclusion_range]
  exact (sourceRadialCurtain_isCompact x d).isClosed.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_subtype_val)

def sourceCapSlitContraction :
    (ContinuousMap.id (SourceCapSlit x d)).Homotopy
      (ContinuousMap.const (SourceCapSlit x d) (sourceCapSlitOrigin x d)) where
  toFun tq := ⟨(1-(tq.1:ℝ)) • tq.2.val,
    sourceCurtainComplement_smul x d tq.2.val tq.2.property _
      (sub_nonneg.mpr tq.1.property.2) (by linarith [tq.1.property.1])⟩
  continuous_toFun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  map_zero_left q := by
    apply Subtype.ext
    change (1-(0:ℝ)) • q.val=q.val
    simp only [sub_zero,one_smul]
  map_one_left q := by
    apply Subtype.ext
    change (1-(1:ℝ)) • q.val=(0:E4)
    simp only [sub_self,zero_smul]

theorem sourceCapSlitContraction_value (t : I) (q : SourceCapSlit x d) :
    (sourceCapSlitContraction x d (t,q)).val=(1-(t:ℝ)) • q.val := rfl

theorem sourceCapSlitContraction_origin (t : I) :
    sourceCapSlitContraction x d (t,sourceCapSlitOrigin x d)=sourceCapSlitOrigin x d := by
  apply Subtype.ext
  exact smul_zero _

def sourceCapSlitHomotopyEquivPoint : ContinuousMap.HomotopyEquiv (SourceCapSlit x d) PUnit where
  toFun := ContinuousMap.const (SourceCapSlit x d) PUnit.unit
  invFun := ContinuousMap.const PUnit (sourceCapSlitOrigin x d)
  left_inv := by
    change (ContinuousMap.const (SourceCapSlit x d) (sourceCapSlitOrigin x d)).Homotopic
      (ContinuousMap.id (SourceCapSlit x d))
    exact ⟨(sourceCapSlitContraction x d).symm⟩
  right_inv := by
    have h : (ContinuousMap.const (SourceCapSlit x d) PUnit.unit).comp
        (ContinuousMap.const PUnit (sourceCapSlitOrigin x d)) = ContinuousMap.id PUnit := by
      apply ContinuousMap.ext
      intro z
      cases z
      rfl
    rw [h]

#print axioms sourceCapSlitInclusion_range_open
#print axioms sourceCapSlitContraction
#print axioms sourceCapSlitContraction_origin
#print axioms sourceCapSlitHomotopyEquivPoint
end KnotHolonomy.ContractRevision20261109.SourceActualCapSlitContraction
