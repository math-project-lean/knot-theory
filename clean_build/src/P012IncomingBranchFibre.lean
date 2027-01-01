import P012IncomingFrame
import P012OutgoingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012IncomingBranch
open KnotHolonomy.FullContracts20261013.ASDAdjoint

universe u v w
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {I : Type v} (E : I → V ≃ₗᵢ[ℝ] AdjointModel)

/-- Native chart representatives; I will be the registry of original selected
incoming charts at one fixed physical point. -/
abbrev NativeRepresentative := I × AdjointModel

def nativeValue (r : NativeRepresentative (I:=I)) : V := (E r.1).symm r.2

def nativeRepSetoid : Setoid (NativeRepresentative (I:=I)) :=
  Setoid.ker (nativeValue E)

/-- The branch fibre is the quotient of original native chart representatives.
It is not defined to be the model vector space. -/
def PhysicalBranchFibre := Quotient (nativeRepSetoid E)

def inNativeChart (i : I) (l : AdjointModel) : PhysicalBranchFibre E :=
  Quotient.mk _ (i,l)

def physicalValue : PhysicalBranchFibre E → V :=
  Quotient.lift (nativeValue E) (fun _ _ h=>h)

/-- The exact fibre change between two registered native frames. The concrete
incoming specialization below must identify this with original physical
chart changes on the regular locus. -/
def nativeFibreChange (i j : I) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  (E i).symm.trans (E j)

theorem native_classes_equal_iff (i j : I) (l m : AdjointModel) :
    inNativeChart E i l=inNativeChart E j m ↔ nativeFibreChange E i j l=m := by
  constructor
  · intro h
    have e := congrArg (physicalValue E) h
    change (E i).symm l=(E j).symm m at e
    change E j ((E i).symm l)=m
    rw [e,LinearIsometryEquiv.apply_symm_apply]
  · intro h
    apply Quotient.sound
    change (E i).symm l=(E j).symm m
    rw [←h]
    exact ((E j).symm_apply_apply _).symm

theorem native_change_identity (i : I) (l : AdjointModel) :
    nativeFibreChange E i i l=l := (E i).apply_symm_apply l

theorem native_change_cocycle (i j k : I) (l : AdjointModel) :
    nativeFibreChange E j k (nativeFibreChange E i j l)=nativeFibreChange E i k l := by
  change E k ((E j).symm (E j ((E i).symm l)))=E k ((E i).symm l)
  rw [LinearIsometryEquiv.symm_apply_apply]

def globalNativeFrame (i : I) : V ≃ PhysicalBranchFibre E where
  toFun v := inNativeChart E i (E i v)
  invFun := physicalValue E
  left_inv v := (E i).symm_apply_apply v
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h q =>
      apply Quotient.sound
      exact (E i).symm_apply_apply (nativeValue E q)

theorem frame_reads_every_native_chart (i j : I) (v : V) :
    globalNativeFrame E i v=inNativeChart E j (E j v) := by
  apply Quotient.sound
  change (E i).symm (E i v)=(E j).symm (E j v)
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem frame_independent_of_registered_chart (i j : I) :
    globalNativeFrame E i=globalNativeFrame E j := by
  apply Equiv.ext
  intro v
  exact frame_reads_every_native_chart E i j v

def nativeChartCoordinates (i : I) : PhysicalBranchFibre E ≃ AdjointModel :=
  (globalNativeFrame E i).symm.trans (E i).toEquiv

theorem native_chart_coordinate_read (i j : I) (l : AdjointModel) :
    nativeChartCoordinates E i (inNativeChart E j l)=nativeFibreChange E j i l := rfl

theorem native_frame_coordinate_read (i j : I) (v : V) :
    nativeChartCoordinates E i (globalNativeFrame E j v)=E i v := by
  change E i ((E j).symm (E j v))=E i v
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The representative transition is exactly the original physical fibre
change whenever both representatives read one and the same physical frame.
The transports between base points belong in the supplied chart isometries. -/
theorem native_change_is_physical
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (i j : I) (C₁ C₂ : F ≃ₗᵢ[ℝ] AdjointModel) (P : V ≃ₗᵢ[ℝ] F)
    (read₁ : ∀ v,E i v=C₁ (P v))
    (read₂ : ∀ v,E j v=C₂ (P v)) (l : AdjointModel) :
    nativeFibreChange E i j l=C₂ (C₁.symm l) := by
  change E j ((E i).symm l)=_
  rw [read₂]
  congr 1
  apply C₁.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (read₁ ((E i).symm l)).symm.trans ((E i).apply_symm_apply l)

theorem quotient_matches_physical_chart_changes
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (i j : I) (C₁ C₂ : F ≃ₗᵢ[ℝ] AdjointModel) (P : V ≃ₗᵢ[ℝ] F)
    (read₁ : ∀ v,E i v=C₁ (P v))
    (read₂ : ∀ v,E j v=C₂ (P v)) (l m : AdjointModel) :
    inNativeChart E i l=inNativeChart E j m ↔ C₂ (C₁.symm l)=m := by
  rw [native_classes_equal_iff,native_change_is_physical E i j C₁ C₂ P read₁ read₂]

/-- Version with dependent physical-fibre transports already bundled into
ordinary equivalences, so no replacement normed structure is needed. -/
theorem native_change_is_physical_equiv
    {F : Type w} (i j : I) (C₁ C₂ : F ≃ AdjointModel) (P : V ≃ F)
    (read₁ : ∀ v,E i v=C₁ (P v))
    (read₂ : ∀ v,E j v=C₂ (P v)) (l : AdjointModel) :
    nativeFibreChange E i j l=C₂ (C₁.symm l) := by
  change E j ((E i).symm l)=_
  rw [read₂]
  congr 1
  apply C₁.injective
  rw [Equiv.apply_symm_apply]
  exact (read₁ ((E i).symm l)).symm.trans ((E i).apply_symm_apply l)

def regularPhysicalIdentification {F : Type w} (P : V ≃ F) (i : I) :
    PhysicalBranchFibre E ≃ F :=
  (globalNativeFrame E i).symm.trans P

theorem regular_identification_in_chart {F : Type w} (P : V ≃ F)
    (i j : I) (C : F ≃ AdjointModel) (read : ∀ v,E j v=C (P v))
    (l : AdjointModel) :
    regularPhysicalIdentification E P i (inNativeChart E j l)=C.symm l := by
  apply C.injective
  change C (P ((E j).symm l))=C (C.symm l)
  rw [Equiv.apply_symm_apply,←read,LinearIsometryEquiv.apply_symm_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012IncomingBranch

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012IncomingBranch.native_change_is_physical_equiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012IncomingBranch.globalNativeFrame
