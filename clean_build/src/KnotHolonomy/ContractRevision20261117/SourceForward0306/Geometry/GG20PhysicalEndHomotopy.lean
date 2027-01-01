import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PhysicalEndProduct
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
variable {K : Representative} {d : ImmersedDisk K}

def fixedEndTime : Completion.PositiveTime := ⟨1,by change (0:ℝ)<1; norm_num⟩

def endTimeContraction (t : unitInterval) (u : Completion.PositiveTime) : Completion.PositiveTime :=
  ⟨(1-(t:ℝ))*(u:ℝ)+(t:ℝ),by
    change 0 < (1-(t:ℝ))*(u:ℝ)+(t:ℝ)
    have hu : 0 < (u:ℝ) := u.property
    have ht0 := t.property.1
    have ht1 := t.property.2
    by_cases h : 0 < (t:ℝ)
    · have hm : 0 ≤ (1-(t:ℝ))*(u:ℝ) := mul_nonneg (by linarith) hu.le
      linarith
    · have ht : (t:ℝ)=0 := le_antisymm (le_of_not_gt h) ht0
      simpa [ht] using hu⟩

theorem endTimeContraction_continuous :
    Continuous (fun tu : unitInterval × Completion.PositiveTime => endTimeContraction tu.1 tu.2) := by
  have ht : Continuous (fun tu : unitInterval × Completion.PositiveTime => (tu.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun tu : unitInterval × Completion.PositiveTime => (tu.2:ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (((continuous_const.sub ht).mul hu).add ht).subtype_mk _

def actualPhysicalEndProjection (G : Completion.Geometry d) (side : Bool) :
    C(physicalEndOpen G side,ExteriorOpen (ASDGeometry.endKnot (K := K) side)) :=
  ⟨fun q => (actualPhysicalEndProduct G side q).1,
    (actualPhysicalEndProduct G side).continuous.fst⟩

def actualPhysicalEndSection (G : Completion.Geometry d) (side : Bool) :
    C(ExteriorOpen (ASDGeometry.endKnot (K := K) side),physicalEndOpen G side) :=
  ⟨fun x => (actualPhysicalEndProduct G side).symm (x,fixedEndTime),
    (actualPhysicalEndProduct G side).symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem actualPhysicalEndProjection_section (G : Completion.Geometry d) (side : Bool)
    (x : ExteriorOpen (ASDGeometry.endKnot (K := K) side)) :
    actualPhysicalEndProjection G side (actualPhysicalEndSection G side x)=x := by
  exact congrArg Prod.fst ((actualPhysicalEndProduct G side).apply_symm_apply (x,fixedEndTime))

/-- An explicit homotopy on the original 4D physical end; time contracts to 1
inside PositiveTime and the original knot-complement coordinate is unchanged. -/
def actualPhysicalEndContraction (G : Completion.Geometry d) (side : Bool) :
    (ContinuousMap.id (physicalEndOpen G side)).Homotopy
      ((actualPhysicalEndSection G side).comp (actualPhysicalEndProjection G side)) where
  toFun tq := (actualPhysicalEndProduct G side).symm
    (((actualPhysicalEndProduct G side) tq.2).1,
      endTimeContraction tq.1 ((actualPhysicalEndProduct G side) tq.2).2)
  continuous_toFun := by
    have hc : Continuous (fun tq : unitInterval × physicalEndOpen G side =>
        actualPhysicalEndProduct G side tq.2) :=
      (actualPhysicalEndProduct G side).continuous.comp continuous_snd
    have ht := endTimeContraction_continuous.comp (continuous_fst.prodMk hc.snd)
    exact (actualPhysicalEndProduct G side).symm.continuous.comp (hc.fst.prodMk ht)
  map_zero_left q := by
    change (actualPhysicalEndProduct G side).symm _ = q
    convert (actualPhysicalEndProduct G side).symm_apply_apply q using 1
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [endTimeContraction]
  map_one_left q := by
    change (actualPhysicalEndProduct G side).symm _ = (actualPhysicalEndProduct G side).symm _
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [endTimeContraction,fixedEndTime]

theorem actualPhysicalEndContraction_fixed (G : Completion.Geometry d) (side : Bool)
    (t : unitInterval) (x : ExteriorOpen (ASDGeometry.endKnot (K := K) side)) :
    actualPhysicalEndContraction G side (t,actualPhysicalEndSection G side x)=actualPhysicalEndSection G side x := by
  change (actualPhysicalEndProduct G side).symm _ = (actualPhysicalEndProduct G side).symm _
  congr 1
  change (((actualPhysicalEndProduct G side) ((actualPhysicalEndProduct G side).symm (x,fixedEndTime))).1,
    endTimeContraction t (((actualPhysicalEndProduct G side) ((actualPhysicalEndProduct G side).symm (x,fixedEndTime))).2)) = _
  rw [Homeomorph.apply_symm_apply]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [endTimeContraction,fixedEndTime]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPhysicalEndContraction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPhysicalEndContraction_fixed
