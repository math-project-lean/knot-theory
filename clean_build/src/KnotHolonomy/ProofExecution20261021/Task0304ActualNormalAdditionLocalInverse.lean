import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace
import KnotHolonomy.ProofExecution20261021.Task0304ActualSmoothNormalProjector
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic

/-!
SOURCE ONLY: no elaboration, native run, or printer has been performed.

At each actual zero normal, a smooth fixed-chart normal frame supplied by M356
is inserted into M333's literal inherited-topology normal-space coordinates.
The coordinate map Phi(y,z)=i(d.symm y)+A(y)z has the actual tangent-plus-normal
invertible derivative at (d p,0). An actual open derivative-invertibility shrink
of the IFT map gives C-infinity inverse coordinates at EVERY target point.
No smooth normal atlas, embedding, compactness, global frame, or tube provider
is assumed. Only the SAME arbitrary-universe manifold and smooth immersion
are inputs. This is local ambient E4 addition, with no unit-ball margin claim.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Unknotting.SphereChart

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalAdditionLocalInverse

open Task0304ActualPacketNormalPlanes Task0304ActualNormalTotalSpace
open Task0304ActualSmoothNormalProjector

-- Exact accepted M333 inherited-topology constructor. Its actual old frame is
-- not selected: the input below is the NEW smooth M356 frame on the fixed chart.
open private normalHomeomorphFromFrame frameCoordinates from
  KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTotalSpace

private def isoOfIsometry (A : Plane →L[ℝ] SphereChart.E4) (hA : Isometry A) :
    Plane →ₗᵢ[ℝ] SphereChart.E4 :=
  { A.toLinearMap with norm_map' := hA.norm_map_of_map_zero (map_zero A) }

private theorem isoOfIsometry_clm (A : Plane →L[ℝ] SphereChart.E4) (hA : Isometry A) :
    (isoOfIsometry A hA).toContinuousLinearMap = A := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

/-- Turn one actual Homeomorph of open subtypes into an actual partial map.
The explicit defaults avoid a global Nonempty premise; later y0 is the zero
normal supplied by the already quantified p. Values off the domains are unused. -/
private def openFromSubtype
    {Y : Type u} [TopologicalSpace Y]
    (S : Set Y) (W : Set (Plane × Plane)) (hS : IsOpen S) (hW : IsOpen W)
    (H : S ≃ₜ W) (y0 : Y) (w0 : Plane × Plane) :
    OpenPartialHomeomorph Y (Plane × Plane) := by
  classical
  exact {
    toFun y := if hy : y ∈ S then (H ⟨y,hy⟩).val else w0
    invFun w := if hw : w ∈ W then (H.symm ⟨w,hw⟩).val else y0
    source := S
    target := W
    map_source' := by
      intro y hy
      simp only [dif_pos hy]
      exact (H ⟨y,hy⟩).property
    map_target' := by
      intro w hw
      simp only [dif_pos hw]
      exact (H.symm ⟨w,hw⟩).property
    left_inv' := by
      intro y hy
      simp only [dif_pos hy, dif_pos (H ⟨y,hy⟩).property]
      exact congrArg Subtype.val (H.symm_apply_apply ⟨y,hy⟩)
    right_inv' := by
      intro w hw
      simp only [dif_pos hw, dif_pos (H.symm ⟨w,hw⟩).property]
      exact congrArg Subtype.val (H.apply_symm_apply ⟨w,hw⟩)
    continuousOn_toFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have h : Continuous (fun y : S => (H y).val) :=
        continuous_subtype_val.comp H.continuous
      exact h.congr (fun y => by
        change (H y).val = if hy : y.val ∈ S then (H ⟨y.val,hy⟩).val else w0
        rw [dif_pos y.property])
    continuousOn_invFun := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have h : Continuous (fun w : W => (H.symm w).val) :=
        continuous_subtype_val.comp H.symm.continuous
      exact h.congr (fun w => by
        change (H.symm w).val = if hw : w.val ∈ W then (H.symm ⟨w.val,hw⟩).val else y0
        rw [dif_pos w.property])
    open_source := hS
    open_target := hW
  }

private theorem openFromSubtype_apply
    {Y : Type u} [TopologicalSpace Y]
    (S : Set Y) (W : Set (Plane × Plane)) (hS : IsOpen S) (hW : IsOpen W)
    (H : S ≃ₜ W) (y0 : Y) (w0 : Plane × Plane) (y : Y) (hy : y ∈ S) :
    openFromSubtype S W hS hW H y0 w0 y = (H ⟨y,hy⟩).val := by
  classical
  change (if h : y ∈ S then (H ⟨y,h⟩).val else w0) = (H ⟨y,hy⟩).val
  rw [dif_pos hy]

private theorem openFromSubtype_symm_apply
    {Y : Type u} [TopologicalSpace Y]
    (S : Set Y) (W : Set (Plane × Plane)) (hS : IsOpen S) (hW : IsOpen W)
    (H : S ≃ₜ W) (y0 : Y) (w0 : Plane × Plane) (w : Plane × Plane) (hw : w ∈ W) :
    (openFromSubtype S W hS hW H y0 w0).symm w = (H.symm ⟨w,hw⟩).val := by
  classical
  change (if h : w ∈ W then (H.symm ⟨w,h⟩).val else y0) = (H.symm ⟨w,hw⟩).val
  rw [dif_pos hw]

private def chartBaseHomeomorph
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (d : OpenPartialHomeomorph X Plane) (V : Set Plane) (hVsub : V ⊆ d.target) :
    {x : X // x ∈ d.source ∧ d x ∈ V} ≃ₜ V where
  toFun x := ⟨d x.val,x.property.2⟩
  invFun y := ⟨d.symm y.val, d.map_target (hVsub y.property), by
    simpa only [d.right_inv (hVsub y.property)] using y.property⟩
  left_inv x := Subtype.ext (d.left_inv x.property.1)
  right_inv y := Subtype.ext (d.right_inv (hVsub y.property))
  continuous_toFun :=
    ((d.continuousOn.mono (by intro x hx; exact hx.1)).domRestrict).subtype_mk _
  continuous_invFun :=
    ((d.symm.continuousOn.mono hVsub).domRestrict).subtype_mk _

private def productSubtypeHomeomorph (V : Set Plane) :
    (V × Plane) ≃ₜ (V ×ˢ (Set.univ : Set Plane)) where
  toFun w := ⟨(w.1.val,w.2),w.1.property,Set.mem_univ _⟩
  invFun w := (⟨w.val.1,w.property.1⟩,w.val.2)
  left_inv w := by cases w; rfl
  right_inv w := by apply Subtype.ext; rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun := by
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

private theorem actual_normal_coordinates
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X)
    (d : OpenPartialHomeomorph X Plane) (hp : p ∈ d.source)
    (V : Set Plane) (hV : IsOpen V) (hVsub : V ⊆ d.target) (hpV : d p ∈ V)
    (A : Plane → Plane →L[ℝ] SphereChart.E4) (hA : ContDiffOn ℝ ∞ A V)
    (hFrame : ∀ y ∈ V, Isometry (A y) ∧ (A y).range = normalPlane X i (d.symm y)) :
    let z0 : normalTotalSpace X i := ⟨(p,0),(normalPlane X i p).zero_mem⟩
    ∃ κ : OpenPartialHomeomorph (normalTotalSpace X i) (Plane × Plane),
      κ.target = V ×ˢ (Set.univ : Set Plane) ∧ z0 ∈ κ.source ∧ κ z0 = (d p,0) ∧
      (∀ z ∈ κ.source, (κ z).1 = d z.val.1 ∧
        (κ z).2 = ⟪A (d z.val.1) normalVector,z.val.2⟫_ℝ • normalVector +
          ⟪A (d z.val.1) tangentVector,z.val.2⟫_ℝ • tangentVector) ∧
      (∀ w ∈ κ.target, (κ.symm w).val = (d.symm w.1,A w.1 w.2)) := by
  classical
  dsimp only
  let z0 : normalTotalSpace X i := ⟨(p,0),(normalPlane X i p).zero_mem⟩
  let U : Set X := {x | x ∈ d.source ∧ d x ∈ V}
  have hU : IsOpen U := d.continuousOn.isOpen_inter_preimage d.open_source hV
  have hpU : p ∈ U := ⟨hp,hpV⟩
  let AF : U → Plane →ₗᵢ[ℝ] SphereChart.E4 :=
    fun q => isoOfIsometry (A (d q.val)) (hFrame _ q.property.2).1
  have hAF : Continuous (fun q => (AF q).toContinuousLinearMap) := by
    have h : Continuous (fun q : U => A (d q.val)) :=
      (hA.continuousOn.comp
        (d.continuousOn.mono (show U ⊆ d.source from fun q hq => hq.1))
        (show MapsTo d U V from fun q hq => hq.2)).domRestrict
    apply h.congr
    intro q
    exact (isoOfIsometry_clm _ _).symm
  have hRange : ∀ q : U, (AF q).toLinearMap.range = normalPlane X i q.val := by
    intro q
    change (A (d q.val)).range = normalPlane X i q.val
    rw [(hFrame _ q.property.2).2,d.left_inv q.property.1]
  let S : Set (normalTotalSpace X i) := normalProjection X i ⁻¹' U
  have hS : IsOpen S := hU.preimage (normalProjection_continuous X i)
  let W : Set (Plane × Plane) := V ×ˢ (Set.univ : Set Plane)
  have hW : IsOpen W := hV.prod isOpen_univ
  let H0 := normalHomeomorphFromFrame X i U AF hAF hRange
  let H1 := (chartBaseHomeomorph X d V hVsub).prodCongr (Homeomorph.refl Plane)
  let H : S ≃ₜ W := H0.trans (H1.trans (productSubtypeHomeomorph V))
  let κ := openFromSubtype S W hS hW H z0 (d p,0)
  have hκ0 : z0 ∈ κ.source := hpU
  have hforward : ∀ z ∈ κ.source, (κ z).1 = d z.val.1 ∧
      (κ z).2 = ⟪A (d z.val.1) normalVector,z.val.2⟫_ℝ • normalVector +
        ⟪A (d z.val.1) tangentVector,z.val.2⟫_ℝ • tangentVector := by
    intro z hz
    rw [openFromSubtype_apply S W hS hW H z0 (d p,0) z hz]
    constructor <;> rfl
  have hinverse : ∀ w ∈ κ.target,
      (κ.symm w).val = (d.symm w.1,A w.1 w.2) := by
    intro w hw
    rw [openFromSubtype_symm_apply S W hS hW H z0 (d p,0) w hw]
    change (d.symm w.1, A (d (d.symm w.1)) w.2) = _
    rw [d.right_inv (hVsub hw.1)]
  refine ⟨κ,rfl,hκ0,?_,hforward,hinverse⟩
  apply Prod.ext
  · exact (hforward z0 hκ0).1
  · change (κ z0).2 = 0
    rw [(hforward z0 hκ0).2]
    change ⟪A (d p) normalVector,(0 : SphereChart.E4)⟫_ℝ • normalVector +
      ⟪A (d p) tangentVector,(0 : SphereChart.E4)⟫_ℝ • tangentVector = 0
    simp only [inner_zero_right, zero_smul, add_zero]

private theorem split_derivative_equiv
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X)
    (T A : Plane →L[ℝ] SphereChart.E4) (hT : Injective T)
    (hTrange : T.range = tangentPlane X i p)
    (hA : Isometry A) (hArange : A.range = normalPlane X i p) :
    ∃ B : (Plane × Plane) ≃L[ℝ] SphereChart.E4,
      B.toContinuousLinearMap = T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        A.comp (ContinuousLinearMap.snd ℝ Plane Plane) := by
  let D : (Plane × Plane) →L[ℝ] SphereChart.E4 :=
    T.comp (ContinuousLinearMap.fst ℝ Plane Plane) +
      A.comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have hcompl : IsCompl T.range A.range := by
    rw [hTrange,hArange]
    exact tangent_normal_isCompl X i p
  have hker : D.ker = ⊥ := by
    apply (LinearMap.ker_eq_bot' (f := D.toLinearMap)).2
    rintro ⟨s,t⟩ h0
    change T s + A t = 0 at h0
    have hTs : T s ∈ T.range := ⟨s,rfl⟩
    have hAt : A t ∈ A.range := ⟨t,rfl⟩
    have hsum : T s + A t ∈ A.range := by rw [h0]; exact A.range.zero_mem
    have hTsA : T s ∈ A.range := by
      simpa only [add_sub_cancel_right] using A.range.sub_mem hsum hAt
    have hTs0 : T s = 0 := Submodule.disjoint_def.mp hcompl.disjoint _ hTs hTsA
    have hs : s = 0 := hT (hTs0.trans (map_zero T).symm)
    have hAt0 : A t = 0 := by simpa only [hTs0,zero_add] using h0
    have ht : t = 0 := hA.injective (hAt0.trans (map_zero A).symm)
    exact Prod.ext hs ht
  have hPr := projector_ranges X i p
  have hsurj : Surjective D := by
    intro v
    have hvT : tangentProjector X i p v ∈ T.range := by
      rw [hTrange,← hPr.1]
      exact ⟨v,rfl⟩
    have hvN : normalProjector X i p v ∈ A.range := by
      rw [hArange,← hPr.2]
      exact ⟨v,rfl⟩
    obtain ⟨s,hs⟩ := hvT
    obtain ⟨t,ht⟩ := hvN
    refine ⟨(s,t),?_⟩
    change T s + A t = v
    calc
      T s + A t = tangentProjector X i p v + normalProjector X i p v :=
        congrArg₂ (fun x y : SphereChart.E4 => x + y) hs ht
      _ = v := tangent_normal_decomposition X i p v
  have hrange : D.range = ⊤ := (LinearMap.range_eq_top (f := D.toLinearMap)).2 hsurj
  refine ⟨ContinuousLinearEquiv.ofBijective D hker hrange,?_⟩
  exact ContinuousLinearEquiv.coe_ofBijective D hker hrange

private theorem phi_smooth_and_derivative
    (f : Plane → SphereChart.E4) (A : Plane → Plane →L[ℝ] SphereChart.E4)
    (V : Set Plane) (hV : IsOpen V) (y0 : Plane) (hy0 : y0 ∈ V)
    (hf : ContDiffOn ℝ ∞ f V) (hA : ContDiffOn ℝ ∞ A V) :
    ContDiffOn ℝ ∞ (fun w : Plane × Plane => f w.1 + A w.1 w.2)
      (V ×ˢ (Set.univ : Set Plane)) ∧
    HasFDerivAt (fun w : Plane × Plane => f w.1 + A w.1 w.2)
      ((fderiv ℝ f y0).comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        (A y0).comp (ContinuousLinearMap.snd ℝ Plane Plane)) (y0,0) := by
  have hfP : ContDiffOn ℝ ∞ (fun w : Plane × Plane => f w.1)
      (V ×ˢ (Set.univ : Set Plane)) :=
    hf.comp contDiff_fst.contDiffOn (by intro w hw; exact hw.1)
  have hAP : ContDiffOn ℝ ∞ (fun w : Plane × Plane => A w.1)
      (V ×ˢ (Set.univ : Set Plane)) :=
    hA.comp contDiff_fst.contDiffOn (by intro w hw; exact hw.1)
  have hsmooth : ContDiffOn ℝ ∞ (fun w : Plane × Plane => f w.1 + A w.1 w.2)
      (V ×ˢ (Set.univ : Set Plane)) := hfP.add (hAP.clm_apply contDiff_snd.contDiffOn)
  have hfAt := (hf.contDiffAt (hV.mem_nhds hy0)).differentiableAt (by simp)
  have hAAt := (hA.contDiffAt (hV.mem_nhds hy0)).differentiableAt (by simp)
  have hfst : HasFDerivAt (Prod.fst : Plane × Plane → Plane)
      (ContinuousLinearMap.fst ℝ Plane Plane) (y0,0) :=
    (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hsnd : HasFDerivAt (Prod.snd : Plane × Plane → Plane)
      (ContinuousLinearMap.snd ℝ Plane Plane) (y0,0) :=
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt
  have hF := hfAt.hasFDerivAt.comp (y0,0) hfst
  have hEval := (hAAt.hasFDerivAt.comp (y0,0) hfst).clm_apply hsnd
  have hDeriv := hF.add hEval
  refine ⟨hsmooth,?_⟩
  convert hDeriv using 1
  · funext w
    rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_zero, add_zero, Function.comp_def]

private theorem smooth_local_inverse_on
    (Phi : (Plane × Plane) → SphereChart.E4) (q0 : Plane × Plane)
    (U : Set (Plane × Plane)) (hU : IsOpen U) (hq0 : q0 ∈ U)
    (hPhi : ContDiffOn ℝ ∞ Phi U) (L : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (h0 : HasFDerivAt Phi L.toContinuousLinearMap q0) :
    ∃ G : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4,
      q0 ∈ G.source ∧ (G : (Plane × Plane) → SphereChart.E4) = Phi ∧ G.source ⊆ U ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target := by
  classical
  have hPhiAt : ContDiffAt ℝ ∞ Phi q0 := hPhi.contDiffAt (hU.mem_nhds hq0)
  let e : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4 :=
    hPhiAt.toOpenPartialHomeomorph Phi h0 (by simp)
  have hDcont : ContinuousAt (fderiv ℝ Phi) q0 :=
    (hPhi.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hq0)
  have hD0 : (fderiv ℝ Phi q0).IsInvertible := by
    rw [h0.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  have hDnear : ∀ᶠ x in 𝓝 q0, (fderiv ℝ Phi x).IsInvertible :=
    hDcont.eventually hD0.eventually_nhds
  have hgood : {x | x ∈ U ∧ (fderiv ℝ Phi x).IsInvertible} ∈ 𝓝 q0 :=
    Filter.inter_mem (hU.mem_nhds hq0) hDnear
  obtain ⟨W,hWU,hWopen,hq0W⟩ := mem_nhds_iff.mp hgood
  let G : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4 := e.restrOpen W hWopen
  have hsrc : ∀ x ∈ G.source, x ∈ U ∧ (fderiv ℝ Phi x).IsInvertible := by
    intro x hx
    exact hWU hx.2
  have hq0G : q0 ∈ G.source :=
    ⟨hPhiAt.mem_toOpenPartialHomeomorph_source h0 (by simp),hq0W⟩
  have hforward : ContDiffOn ℝ ∞ G G.source := by
    change ContDiffOn ℝ ∞ Phi G.source
    exact hPhi.mono (fun x hx => (hsrc x hx).1)
  have hinverse : ContDiffOn ℝ ∞ G.symm G.target := by
    intro y hy
    have hx := hsrc (G.symm y) (G.map_target hy)
    have hPhiInner : ContDiffAt ℝ ∞ Phi (G.symm y) :=
      hPhi.contDiffAt (hU.mem_nhds hx.1)
    rcases hx.2 with ⟨B,hB⟩
    have hderiv : HasFDerivAt G B.toContinuousLinearMap (G.symm y) := by
      change HasFDerivAt Phi B.toContinuousLinearMap (G.symm y)
      rw [hB]
      exact (hPhiInner.differentiableAt (by simp)).hasFDerivAt
    have hSmooth : ContDiffAt ℝ ∞ G (G.symm y) := by
      change ContDiffAt ℝ ∞ Phi (G.symm y)
      exact hPhiInner
    exact (G.contDiffAt_symm hy hderiv hSmooth).contDiffWithinAt
  exact ⟨G,hq0G,rfl,(fun x hx => (hsrc x hx).1),hforward,hinverse⟩

/-- The actual ambient normal-addition map has a local inverse at EVERY zero
normal. Both coordinate directions are C-infinity on their entire open domains.
All charts/frames/IFT maps are constructed from the SAME supplied immersion. -/
theorem actual_normal_addition_local_inverse :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) (p : X),
let N := normalTotalSpace X i
let z0 : N := ⟨(p,0),(normalPlane X i p).zero_mem⟩
let T : N → SphereChart.E4 := fun z => i z.val.1 + z.val.2
∃ (d : OpenPartialHomeomorph X Plane) (V : Set Plane)
    (A : Plane → Plane →L[ℝ] SphereChart.E4)
    (κ : OpenPartialHomeomorph N (Plane × Plane))
    (G : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4)
    (B : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (h : OpenPartialHomeomorph N SphereChart.E4),
  d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X ∧ p ∈ d.source ∧
  IsOpen V ∧ d p ∈ V ∧ V ⊆ d.target ∧ ContDiffOn ℝ ∞ A V ∧
  (∀ y ∈ V, Isometry (A y) ∧ (A y).range = normalPlane X i (d.symm y)) ∧
  κ.target = V ×ˢ (Set.univ : Set Plane) ∧ z0 ∈ κ.source ∧ κ z0 = (d p,0) ∧
  (∀ z ∈ κ.source, (κ z).1 = d z.val.1 ∧
    (κ z).2 = ⟪A (d z.val.1) normalVector,z.val.2⟫_ℝ • normalVector +
      ⟪A (d z.val.1) tangentVector,z.val.2⟫_ℝ • tangentVector) ∧
  (∀ w ∈ κ.target, (κ.symm w).val = (d.symm w.1,A w.1 w.2)) ∧
  (d p,0) ∈ G.source ∧ G.source ⊆ κ.target ∧
  (∀ w ∈ G.source, G w = i (d.symm w.1) + A w.1 w.2) ∧
  ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
  B.toContinuousLinearMap =
    (fderiv ℝ (fun y : Plane => i (d.symm y)) (d p)).comp
      (ContinuousLinearMap.fst ℝ Plane Plane) +
    (A (d p)).comp (ContinuousLinearMap.snd ℝ Plane Plane) ∧
  HasFDerivAt (fun w : Plane × Plane => i (d.symm w.1) + A w.1 w.2)
    B.toContinuousLinearMap (d p,0) ∧
  h = κ.trans G ∧ z0 ∈ h.source ∧ h z0 = i p ∧
  (∀ z ∈ h.source, h z = T z) ∧ h.target = G.target ∧
  (∀ y ∈ h.target, κ (h.symm y) = G.symm y) ∧
  ContDiffOn ℝ ∞ (fun y => κ (h.symm y)) h.target := by
  intro X _ _ _ i hiSmooth hiImm p
  dsimp only
  let z0 : normalTotalSpace X i := ⟨(p,0),(normalPlane X i p).zero_mem⟩
  let T : normalTotalSpace X i → SphereChart.E4 := fun z => i z.val.1 + z.val.2
  let d : OpenPartialHomeomorph X Plane := chartAt Plane p
  have hp : p ∈ d.source := mem_chart_source Plane p
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) p
  obtain ⟨V,hV,hpV,hVsub,A,hA,hFrame⟩ :=
    (actual_smooth_normal_projector_and_local_frames X i hiSmooth hiImm).2
      d hd (d p) (d.map_source hp)
  obtain ⟨κ,hκtarget,hκp,hκzero,hκforward,hκinverse⟩ :=
    actual_normal_coordinates X i p d hp V hV hVsub hpV A hA hFrame
  let f : Plane → SphereChart.E4 := fun y => i (d.symm y)
  have hf : ContDiffOn ℝ ∞ f V := by
    have hfTarget : ContDiffOn ℝ ∞ f d.target := by
      intro y hy
      have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm y :=
        contMDiffAt_symm_of_mem_maximalAtlas hd hy
      exact (hiSmooth.contMDiffAt.comp y hs).contDiffAt.contDiffWithinAt
    exact hfTarget.mono hVsub
  let Phi : (Plane × Plane) → SphereChart.E4 := fun w => f w.1 + A w.1 w.2
  have hAnalytic := phi_smooth_and_derivative f A V hV (d p) hpV hf hA
  have hData := (fixedChart_derivative_family X i hiSmooth hiImm d hd).2
    (d p) (d.map_source hp)
  have hTrange : (fderiv ℝ f (d p)).range = tangentPlane X i p := by
    simpa only [d.left_inv hp] using hData.2
  have hArange : (A (d p)).range = normalPlane X i p := by
    simpa only [d.left_inv hp] using (hFrame (d p) hpV).2
  obtain ⟨B,hB⟩ := split_derivative_equiv X i p (fderiv ℝ f (d p)) (A (d p))
    hData.1 hTrange (hFrame (d p) hpV).1 hArange
  have hPhiB : HasFDerivAt Phi B.toContinuousLinearMap (d p,0) := by
    rw [hB]
    exact hAnalytic.2
  obtain ⟨G,hGzero,hGfun,hGsource,hGforward,hGinverse⟩ :=
    smooth_local_inverse_on Phi (d p,0) (V ×ˢ (Set.univ : Set Plane))
      (hV.prod isOpen_univ) ⟨hpV,Set.mem_univ _⟩ hAnalytic.1 B hPhiB
  have hGκ : G.source ⊆ κ.target := by rw [hκtarget]; exact hGsource
  let h : OpenPartialHomeomorph (normalTotalSpace X i) SphereChart.E4 := κ.trans G
  have hz0h : z0 ∈ h.source := by
    refine ⟨hκp,?_⟩
    change κ z0 ∈ G.source
    rw [hκzero]
    exact hGzero
  have hT : ∀ z ∈ h.source, h z = T z := by
    intro z hz
    have hphys := hκinverse (κ z) (κ.map_source hz.1)
    rw [κ.left_inv hz.1] at hphys
    change G (κ z) = i z.val.1 + z.val.2
    rw [hGfun]
    change i (d.symm (κ z).1) + A (κ z).1 (κ z).2 = _
    rw [hphys]
  have hTzero : h z0 = i p := by
    calc
      h z0 = T z0 := hT z0 hz0h
      _ = i p := by simp only [T,z0,add_zero]
  have htarget : h.target = G.target := by
    ext y
    change (y ∈ G.target ∧ G.symm y ∈ κ.target) ↔ y ∈ G.target
    exact ⟨fun hy => hy.1,fun hy => ⟨hy,hGκ (G.map_target hy)⟩⟩
  have hCoords : ∀ y ∈ h.target, κ (h.symm y) = G.symm y := by
    intro y hy
    have hyG : y ∈ G.target := by simpa only [htarget] using hy
    change κ (κ.symm (G.symm y)) = G.symm y
    exact κ.right_inv (hGκ (G.map_target hyG))
  have hInverseCoords : ContDiffOn ℝ ∞ (fun y => κ (h.symm y)) h.target := by
    apply (hGinverse.mono (by intro y hy; simpa only [htarget] using hy)).congr
    intro y hy
    exact hCoords y hy
  refine ⟨d,V,A,κ,G,B,h,hd,hp,hV,hpV,hVsub,hA,hFrame,hκtarget,hκp,hκzero,
    hκforward,hκinverse,hGzero,hGκ,?_,hGforward,hGinverse,hB,hPhiB,rfl,hz0h,hTzero,
    hT,htarget,hCoords,hInverseCoords⟩
  intro w hw
  exact congrFun hGfun w

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalAdditionLocalInverse
