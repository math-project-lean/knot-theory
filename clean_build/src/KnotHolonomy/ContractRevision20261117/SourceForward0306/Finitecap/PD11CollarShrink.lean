import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD11Interior
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06UniformPositiveWindow

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
open DG01

/-- A genuine collar has cofinally small open neighborhoods of its compact
boundary, and the same boundary inclusion is a homotopy equivalence for
every one of these neighborhoods. -/
theorem shrinkCollar {F : Type} [TopologicalSpace F] {B W : Set F}
    [CompactSpace B] {ε : ℝ} (hε : 0 < ε)
    (H : ↥(B ×ˢ Ico 0 ε) ≃ₜ W) (hW : IsOpen W)
    (hzero : ∀ b : B, (H ⟨(b.val, 0), b.property, le_rfl, hε⟩).val = b.val)
    (A : Set F) (hA : IsOpen A) (hBA : B ⊆ A) :
    ∃ U : Set F, IsOpen U ∧ ∃ hBU : B ⊆ U, U ⊆ A ∧
      ∃ e : ContinuousMap.HomotopyEquiv B U, e.toFun = subsetEmbedding hBU := by
  let D := ↥(B ×ˢ Ico 0 ε)
  let j : B × ↥(Ico 0 ε) → D :=
    fun z => ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
  have hj : Continuous j :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let g : C(B × ↥(Ico 0 ε), F) :=
    ⟨fun z => (H (j z)).val, continuous_subtype_val.comp (H.continuous.comp hj)⟩
  obtain ⟨r, hr, hrε, hwindow⟩ := SC06.uniform_collar_window hε g A hA
    (fun b => by change (H ⟨(b.val,0),b.property,le_rfl,hε⟩).val ∈ A; rw [hzero]; exact hBA b.property)
  let O : Set D := {z | z.val.2 < r}
  let U : Set F := Subtype.val '' (H '' O)
  have hO : IsOpen O := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  have hU : IsOpen U := hW.isOpenEmbedding_subtypeVal.isOpenMap _ (H.isOpenMap _ hO)
  have hBU : B ⊆ U := by
    intro b hb
    let z : D := ⟨(b,0),hb,le_rfl,hε⟩
    exact ⟨H z, ⟨z,hr,rfl⟩, hzero ⟨b,hb⟩⟩
  have hUA : U ⊆ A := by
    rintro p ⟨w,⟨z,hz,rfl⟩,rfl⟩
    exact hwindow ⟨z.val.1,z.property.1⟩ ⟨z.val.2,z.property.2⟩ hz
  have hUW : U ⊆ W := by
    rintro p ⟨w,_,rfl⟩
    exact w.property
  let i : C(U,W) := subsetEmbedding hUW
  have time_lt (u : U) : (H.symm (i u)).val.2 < r := by
    rcases u.property with ⟨w,⟨z,hz,rfl⟩,he⟩
    have hh : H z = i u := Subtype.ext he
    rw [← hh, H.symm_apply_apply]
    exact hz
  have hKmem (v : ScaleTime × U) :
      (H (scaleHalfCollar B ε (v.1,H.symm (i v.2)))).val ∈ U := by
    refine ⟨H (scaleHalfCollar B ε (v.1,H.symm (i v.2))), ?_, rfl⟩
    refine ⟨scaleHalfCollar B ε (v.1,H.symm (i v.2)), ?_, rfl⟩
    exact (mul_le_of_le_one_left (H.symm (i v.2)).property.2.1
      (sub_le_self 1 v.1.property.1)).trans_lt (time_lt v.2)
  let K : C(ScaleTime × U,U) :=
    ⟨fun v => ⟨(H (scaleHalfCollar B ε (v.1,H.symm (i v.2)))).val, hKmem v⟩,
      (continuous_subtype_val.comp (H.continuous.comp
        ((continuous_scaleHalfCollar B ε).comp
          (continuous_fst.prodMk (H.symm.continuous.comp (i.continuous.comp continuous_snd)))))).subtype_mk hKmem⟩
  have k0 (u : U) : K (scaleTimeZero,u) = u := by
    apply Subtype.ext
    change (H (scaleHalfCollar B ε (scaleTimeZero,H.symm (i u)))).val = u.val
    have hs : scaleHalfCollar B ε (scaleTimeZero,H.symm (i u)) = H.symm (i u) := by
      apply Subtype.ext
      simp [scaleHalfCollar,scaleTimeZero]
    rw [hs,H.apply_symm_apply]
    rfl
  have k1 (u : U) : (K (scaleTimeOne,u)).val ∈ B := by
    let z := H.symm (i u)
    have hs : scaleHalfCollar B ε (scaleTimeOne,z) =
        ⟨(z.val.1,0),z.property.1,le_rfl,hε⟩ := by
      apply Subtype.ext
      simp [scaleHalfCollar,scaleTimeOne]
    change (H (scaleHalfCollar B ε (scaleTimeOne,z))).val ∈ B
    rw [hs,hzero ⟨z.val.1,z.property.1⟩]
    exact z.property.1
  have kf (s : ScaleTime) (u : U) (hb : u.val ∈ B) : K (s,u) = u := by
    let z : D := ⟨(u.val,0),hb,le_rfl,hε⟩
    have hh : H z = i u := Subtype.ext (hzero ⟨u.val,hb⟩)
    have hinv : H.symm (i u) = z := by rw [←hh,H.symm_apply_apply]
    apply Subtype.ext
    change (H (scaleHalfCollar B ε (s,H.symm (i u)))).val = u.val
    rw [hinv]
    have hs : scaleHalfCollar B ε (s,z) = z := by
      apply Subtype.ext
      simp [scaleHalfCollar,z]
    rw [hs]
    exact hzero ⟨u.val,hb⟩
  exact ⟨U,hU,hBU,hUA,verticalEquiv hBU K k0 k1 kf,rfl⟩

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel
open SourceCapFilledSmoothManifold SC07 GC01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalCofinalCollars {A : Set (CapFilledCarrier x d n)}
    (hA : IsCompact A) (hAO : A ⊆ capInteriorOpen x d n hn) :
    ∃ U : Set (CapFilledCarrier x d n), IsOpen U ∧
      ∃ hBU : actualBoundary x d n hn ⊆ U, Disjoint A U ∧
      ∃ e : ContinuousMap.HomotopyEquiv (actualBoundary x d n hn) U,
        e.toFun = subsetEmbedding hBU := by
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI : CompactSpace (actualBoundary x d n hn) :=
    isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨ε,hε,γ,H,hH,hU,_,_,hz,_,_⟩ := actualBoundary_bismooth_collar x d n hn
  have hzero (b : actualBoundary x d n hn) :
      (H ⟨(b.val,0),b.property,le_rfl,hε⟩).val = b.val :=
    (hH _).trans (hz b.val b.property)
  obtain ⟨U,hU,hBU,hUA,e,he⟩ := shrinkCollar hε H hU hzero Aᶜ hA.isClosed.isOpen_compl
    (fun p hp hpa => hp (hAO hpa))
  exact ⟨U,hU,hBU,Set.disjoint_left.mpr (fun _ ha hu => hUA hu ha),e,he⟩

#print axioms shrinkCollar
#print axioms originalCofinalCollars

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD11
