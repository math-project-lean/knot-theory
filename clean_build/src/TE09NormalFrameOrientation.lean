import TE09PositiveCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Manifold IsManifold Module
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

namespace LocalFrame
variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q]

def basis (F : Q ≃ₗ[ℝ] Plane) : Basis (Fin 2) ℝ Q :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map F.symm

def volume (F : Q ≃ₗ[ℝ] Plane) (A : Q [⋀^Fin 2]→ₗ[ℝ] ℝ) : ℝ := A (basis F)

def change (F G : Q ≃ₗ[ℝ] Plane) : Plane ≃L[ℝ] Plane :=
  (G.symm.trans F).toContinuousLinearEquiv

theorem volume_ne_zero (F : Q ≃ₗ[ℝ] Plane) (A : Q [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (hA : A ≠ 0) : volume F A ≠ 0 := by
  intro hz
  exact hA ((A.map_basis_eq_zero_iff (basis F)).mp hz)

/-- The ordinary determinant gives the exact change of the supplied quotient area form. -/
theorem volume_change (F G : Q ≃ₗ[ℝ] Plane) (A : Q [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    volume G A = (change F G : Plane →L[ℝ] Plane).det * volume F A := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let a := A.compLinearMap F.symm.toLinearMap
  have h := congrArg (fun f : Plane [⋀^Fin 2]→ₗ[ℝ] ℝ =>
    f ((change F G).toLinearEquiv.toLinearMap ∘ b)) (a.eq_smul_basis_det b)
  change a ((change F G).toLinearEquiv.toLinearMap ∘ b) =
    a b * b.det ((change F G).toLinearEquiv.toLinearMap ∘ b) at h
  rw [b.det_comp, b.det_self, mul_one] at h
  have hleft : a ((change F G).toLinearEquiv.toLinearMap ∘ b) = volume G A := by
    simp [a, volume, basis, change, AlternatingMap.compLinearMap_apply, Function.comp_def, b]
    congr 1
    funext i
    simp [Basis.map_apply]
  rw [hleft] at h
  exact h.trans (mul_comm _ _)

def correction (negative : Bool) : Plane ≃L[ℝ] Plane :=
  if negative then P018.TE09.planeReflection else ContinuousLinearEquiv.refl ℝ Plane

def correct (F : Q ≃ₗ[ℝ] Plane) (negative : Bool) : Q ≃ₗ[ℝ] Plane :=
  F.trans (correction negative).toLinearEquiv

@[simp] theorem correction_symm (negative : Bool) :
    (correction negative).symm = correction negative := by
  cases negative <;> simp [correction]

@[simp] theorem correction_det (negative : Bool) :
    (correction negative : Plane →L[ℝ] Plane).det = if negative then -1 else 1 := by
  cases negative
  · change LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane) = 1
    exact LinearMap.det_id
  · exact P018.TE09.planeReflection_det

theorem volume_correct (F : Q ≃ₗ[ℝ] Plane) (A : Q [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (negative : Bool) :
    volume (correct F negative) A = (if negative then -1 else 1) * volume F A := by
  rw [volume_change F]
  have h : change F (correct F negative) = (correction negative).symm := by
    apply ContinuousLinearEquiv.ext
    funext v
    simp [change, correct]
  rw [h, correction_symm, correction_det]

theorem positive_change (F G : Q ≃ₗ[ℝ] Plane) (A : Q [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (hF : 0 < volume F A) (hG : 0 < volume G A) :
    0 < (change F G : Plane →L[ℝ] Plane).det := by
  rw [volume_change F G A] at hG
  exact (mul_pos_iff_of_pos_right hF).mp hG

end LocalFrame

/-- A genuine local frame cover, before orienting its fibers. -/
structure SmoothFrameCover (E : M → Type v) [∀y, AddCommGroup (E y)] [∀y, Module ℝ (E y)] where
  Index : Type w
  source : Index → Set M
  source_open : ∀i, IsOpen (source i)
  frame : Index → ∀y, E y ≃ₗ[ℝ] Plane
  cover : univ ⊆ ⋃i, source i
  change_smooth : ∀i j, ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane →L[ℝ] Plane) ∞
    (fun y => (LocalFrame.change (frame i y) (frame j y) : Plane →L[ℝ] Plane))
    (source i ∩ source j)

namespace SmoothFrameCover
variable (C : SmoothFrameCover E)
  (A : ∀y, E y [⋀^Fin 2]→ₗ[ℝ] ℝ)

def volume (i : C.Index) (y : M) : ℝ := LocalFrame.volume (C.frame i y) (A y)

def signedSource (i : C.Index) (negative : Bool) : Set M :=
  if negative then C.source i ∩ C.volume A i ⁻¹' Iio 0
  else C.source i ∩ C.volume A i ⁻¹' Ioi 0

def signedFrame (i : C.Index) (negative : Bool) (y : M) : E y ≃ₗ[ℝ] Plane :=
  LocalFrame.correct (C.frame i y) negative

theorem signedSource_subset (i : C.Index) (negative : Bool) :
    C.signedSource A i negative ⊆ C.source i := by
  cases negative <;> exact inter_subset_left

theorem signedSource_open
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i)) (i : C.Index) (negative : Bool) :
    IsOpen (C.signedSource A i negative) := by
  cases negative
  · exact (hcont i).isOpen_inter_preimage (C.source_open i) isOpen_Ioi
  · exact (hcont i).isOpen_inter_preimage (C.source_open i) isOpen_Iio

theorem signedFrame_positive (i : C.Index) (negative : Bool) {y : M}
    (hy : y ∈ C.signedSource A i negative) :
    0 < LocalFrame.volume (C.signedFrame i negative y) (A y) := by
  rw [signedFrame, LocalFrame.volume_correct]
  cases negative
  · simpa [volume] using (show 0 < C.volume A i y from hy.2)
  · simpa [volume] using neg_pos.mpr (show C.volume A i y < 0 from hy.2)

theorem signedCover (hA : ∀y, A y ≠ 0) :
    univ ⊆ ⋃ (i : C.Index) (negative : Bool), C.signedSource A i negative := by
  intro y _
  obtain ⟨i, hi⟩ := mem_iUnion.mp (C.cover (mem_univ y))
  rcases lt_or_gt_of_ne (LocalFrame.volume_ne_zero (C.frame i y) (A y) (hA y)) with hn | hp
  · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨true, hi, hn⟩⟩
  · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨false, hi, hp⟩⟩

theorem signed_change_eq (i j : C.Index) (negative otherNegative : Bool) (y : M) :
    (LocalFrame.change (C.signedFrame i negative y) (C.signedFrame j otherNegative y) :
      Plane →L[ℝ] Plane) =
    (LocalFrame.correction negative).toContinuousLinearMap.comp
      ((LocalFrame.change (C.frame i y) (C.frame j y)).toContinuousLinearMap.comp
        (LocalFrame.correction otherNegative).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem signed_change_smooth (i j : C.Index) (negative otherNegative : Bool) :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane →L[ℝ] Plane) ∞
      (fun y => (LocalFrame.change (C.signedFrame i negative y)
        (C.signedFrame j otherNegative y) : Plane →L[ℝ] Plane))
      (C.signedSource A i negative ∩ C.signedSource A j otherNegative) := by
  have hsub : C.signedSource A i negative ∩ C.signedSource A j otherNegative ⊆
      C.source i ∩ C.source j := fun _ hy =>
    ⟨C.signedSource_subset A i negative hy.1, C.signedSource_subset A j otherNegative hy.2⟩
  have h := (C.change_smooth i j).mono hsub
  have hL : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane →L[ℝ] Plane) ∞
      (fun _ : M => (LocalFrame.correction negative).toContinuousLinearMap)
      (C.signedSource A i negative ∩ C.signedSource A j otherNegative) := contMDiffOn_const
  have hR : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane →L[ℝ] Plane) ∞
      (fun _ : M => (LocalFrame.correction otherNegative).symm.toContinuousLinearMap)
      (C.signedSource A i negative ∩ C.signedSource A j otherNegative) := contMDiffOn_const
  exact (hL.clm_comp (h.clm_comp hR)).congr (fun y _ => C.signed_change_eq i j negative otherNegative y)

/-- A positive base chart restricted to one sign component of a physical frame. -/
def signedChart
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (B : PositiveBaseAtlas M) (i : B.Index) (j : C.Index) (negative : Bool) : BundleChart E where
  base := ((B.chart i).restrict (C.signedSource A j negative)
    (C.signedSource_open A hcont j negative)).1
  base_smooth := ((B.chart i).restrict (C.signedSource A j negative)
    (C.signedSource_open A hcont j negative)).2
  frame := C.signedFrame j negative

@[simp] theorem signedChart_source
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (B : PositiveBaseAtlas M) (i : B.Index) (j : C.Index) (negative : Bool) :
    (C.signedChart A hcont B i j negative).base.source =
      (B.chart i).1.source ∩ C.signedSource A j negative :=
  (B.chart i).restrict_source (C.signedSource A j negative)
    (C.signedSource_open A hcont j negative)

theorem signedChart_change_smooth
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (B : PositiveBaseAtlas M) (i i' : B.Index) (j j' : C.Index) (negative otherNegative : Bool) :
    ContDiffOn ℝ ∞
      (fun u => ((C.signedChart A hcont B i j negative).change
        (C.signedChart A hcont B i' j' otherNegative)
          ((C.signedChart A hcont B i j negative).base.symm u) : Plane →L[ℝ] Plane))
      ((C.signedChart A hcont B i j negative).overlap
        (C.signedChart A hcont B i' j' otherNegative)) := by
  let a := C.signedChart A hcont B i j negative
  let b := C.signedChart A hcont B i' j' otherNegative
  have hm : MapsTo a.base.symm (a.overlap b)
      (C.signedSource A j negative ∩ C.signedSource A j' otherNegative) := by
    intro u hu
    have ha : a.base.symm u ∈ a.base.source := a.base.map_target hu.1
    have hb : a.base.symm u ∈ b.base.source := hu.2
    exact ⟨(C.signedChart_source A hcont B i j negative ▸ ha).2,
      (C.signedChart_source A hcont B i' j' otherNegative ▸ hb).2⟩
  exact ((C.signed_change_smooth A j j' negative otherNegative).comp
    (a.base_inverse_smooth.mono inter_subset_left) hm).contDiffOn

theorem signedChart_base_positive
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (B : PositiveBaseAtlas M) (i i' : B.Index) (j j' : C.Index) (negative otherNegative : Bool)
    {u : Plane}
    (hu : u ∈ (C.signedChart A hcont B i j negative).overlap
      (C.signedChart A hcont B i' j' otherNegative)) :
    0 < (fderiv ℝ ((C.signedChart A hcont B i' j' otherNegative).base ∘
      (C.signedChart A hcont B i j negative).base.symm) u).det := by
  let a := C.signedChart A hcont B i j negative
  let b := C.signedChart A hcont B i' j' otherNegative
  have ha : a.base.symm u ∈ a.base.source := a.base.map_target hu.1
  have hb : a.base.symm u ∈ b.base.source := hu.2
  have hay : (B.chart i).1.symm u ∈ (B.chart i).1.source :=
    (C.signedChart_source A hcont B i j negative ▸ ha).1
  have hby : (B.chart i).1.symm u ∈ (B.chart i').1.source :=
    (C.signedChart_source A hcont B i' j' otherNegative ▸ hb).1
  have ht : u ∈ (B.chart i).1.target := by
    have h := (B.chart i).1.map_source hay
    have hr : (B.chart i).1 ((B.chart i).1.symm u) = u := a.base.right_inv hu.1
    rwa [hr] at h
  exact B.change_positive i i' u ⟨ht, hby⟩

/-- Local smooth frame coordinates and a continuous nonzero area form produce a
positive atlas on the same fibers. All signs are fixed on open subsets. -/
def orientedAtlas
    (hA : ∀y, A y ≠ 0)
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (B : PositiveBaseAtlas M) : OrientedBundleAtlas E where
  Index := B.Index × C.Index × Bool
  chart i := C.signedChart A hcont B i.1 i.2.1 i.2.2
  cover := by
    intro y _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (B.cover (mem_univ y))
    obtain ⟨j, hj⟩ := mem_iUnion.mp (C.signedCover A hA (mem_univ y))
    obtain ⟨negative, hn⟩ := mem_iUnion.mp hj
    refine mem_iUnion.mpr ⟨⟨i, j, negative⟩, ?_⟩
    rw [C.signedChart_source]
    exact ⟨hi, hn⟩
  frame_change_smooth i j := C.signedChart_change_smooth A hcont B
    i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2
  frame_change_positive := by
    intro i j y hi hj
    exact LocalFrame.positive_change _ _ (A y)
      (C.signedFrame_positive A i.2.1 i.2.2
        (C.signedChart_source A hcont B i.1 i.2.1 i.2.2 ▸ hi).2)
      (C.signedFrame_positive A j.2.1 j.2.2
        (C.signedChart_source A hcont B j.1 j.2.1 j.2.2 ▸ hj).2)
  base_change_positive i j _ hu := C.signedChart_base_positive A hcont B
    i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2 hu

/-- Every resulting local normal frame is positive for the supplied actual area form. -/
theorem orientedAtlas_calibrated
    (hA : ∀y, A y ≠ 0)
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (B : PositiveBaseAtlas M) (i : (C.orientedAtlas A hA hcont B).Index) (y : M)
    (hy : y ∈ ((C.orientedAtlas A hA hcont B).chart i).base.source) :
    0 < LocalFrame.volume (((C.orientedAtlas A hA hcont B).chart i).frame y) (A y) :=
  C.signedFrame_positive A i.2.1 i.2.2
    (C.signedChart_source A hcont B i.1 i.2.1 i.2.2 ▸ hy).2


/-- The restricted base charts remain positive for the original supplied surface orientation. -/
theorem orientedAtlas_base_calibrated
    (hA : ∀y, A y ≠ 0)
    (hcont : ∀i, ContinuousOn (C.volume A i) (C.source i))
    (O : SmoothOrientation (n := 2) M)
    (i : (C.orientedAtlas A hA hcont (positiveBaseAtlas O)).Index) (y : M)
    (hy : y ∈ ((C.orientedAtlas A hA hcont (positiveBaseAtlas O)).chart i).base.source) :
    0 < SmoothBaseChart.volume
      (⟨((C.orientedAtlas A hA hcont (positiveBaseAtlas O)).chart i).base,
        ((C.orientedAtlas A hA hcont (positiveBaseAtlas O)).chart i).base_smooth⟩ :
          SmoothBaseChart M) O y := by
  change 0 < (((positiveBaseAtlas O).chart i.1).restrict
    (C.signedSource A i.2.1 i.2.2) (C.signedSource_open A hcont i.2.1 i.2.2)).volume O y
  rw [SmoothBaseChart.restrict_volume _ O _ _ hy]
  exact positiveBaseAtlas_calibrated O i.1 y
    (C.signedChart_source A hcont (positiveBaseAtlas O) i.1 i.2.1 i.2.2 ▸ hy).1


end SmoothFrameCover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09.SmoothFrameCover.orientedAtlas
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09.SmoothFrameCover.orientedAtlas_calibrated
