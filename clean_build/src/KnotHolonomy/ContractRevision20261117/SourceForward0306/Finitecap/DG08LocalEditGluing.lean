import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08RelativeCoordinatePrism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric Filter
open scoped ContDiff Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
variable {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
variable (f : C(M,Y)) (P : C(I×U,Y))

/-- A local edit on an open source patch, supported in a closed subset
strictly inside that patch. Any time slice outside the support is the
original map, including across the boundary of the source patch. -/
def patchEdit (q : I×M) : Y := by
  classical
  exact if h : q.2 ∈ U then P (q.1,⟨q.2,h⟩) else f q.2

theorem patchEdit_mem (t : I) {p : M} (hp : p ∈ U) :
    patchEdit f P (t,p) = P (t,⟨p,hp⟩) := by
  classical
  exact dite_eq_left hp

theorem patchEdit_outside (hP : ∀ q : I×U, q.2.val ∉ K → P q = f q.2.val)
    (t : I) {p : M} (hp : p ∉ K) : patchEdit f P (t,p) = f p := by
  classical
  unfold patchEdit
  split
  · exact hP _ hp
  · rfl

include hU hK hKU in
theorem patchEdit_continuous (hP : ∀ q : I×U, q.2.val ∉ K → P q = f q.2.val) :
    Continuous (patchEdit f P) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q.2 ∈ U
  · let V : Set (I×M) := Prod.snd ⁻¹' U
    have hV : IsOpen V := hU.preimage continuous_snd
    have hqV : q ∈ V := hq
    apply ContinuousWithinAt.continuousAt _ (hV.mem_nhds hqV)
    let Q : C((Prod.snd ⁻¹' U : Set (I×M)),Y) := P.comp
      ⟨fun z => (z.val.1,⟨z.val.2,z.property⟩),
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩
    rw [continuousWithinAt_iff_continuousAt_domRestrict (patchEdit f P) hqV]
    exact (Q.continuous.congr fun z => (patchEdit_mem f P z.val.1 z.property).symm).continuousAt
  · have hq' : q.2 ∉ K := fun h => hq (hKU h)
    apply (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hq'] with z hz
    exact patchEdit_outside f P hP z.1 hz

#print axioms patchEdit_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
