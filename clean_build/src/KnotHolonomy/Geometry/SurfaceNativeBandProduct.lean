import KnotHolonomy.Geometry.SurfaceRegularLevelAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Actual native product geometry of interior regular closed bands

The original Flow level/band carriers and subtype topologies are retained.
All band charts and ambient compatibility are generated outputs. The chosen
Flow witness is reused throughout; no flow or band geometry is an input field.
The outer level f = 1 is outside this module's scope.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option autoImplicit false
universe u v w z
namespace KnotHolonomy.Geometry.SurfaceNativeBandProduct
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularLevelFlow SurfaceRegularLevelAtlas

abbrev BandVector := ℝ × EuclideanSpace ℝ (Fin 1)
abbrev BandModelSpace := ModelProd ℝ (EuclideanHalfSpace 1)
abbrev bandModel : ModelWithCorners ℝ BandVector BandModelSpace := 𝓘(ℝ).prod (𝓡∂ 1)

private def oneCoordinate : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem oneCoordinate_apply (w : EuclideanSpace ℝ (Fin 1)) :
    oneCoordinate w = w 0 := by
  rfl

/-- The product norm and Euclidean plane norm are related by this genuine
continuous linear equivalence, with the halfspace normal coordinate first. -/
def normalReorder : BandVector ≃L[ℝ] Plane :=
  (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr oneCoordinate).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans pairPlaneEquiv

theorem normalReorder_apply (s : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    (normalReorder (s,w)) 0 = w 0 ∧ (normalReorder (s,w)) 1 = s := by
  have hPair : pairPlaneEquiv.symm (normalReorder (s,w)) = (w 0,s) := by
    simp [normalReorder,oneCoordinate_apply]
  have hCoords : ((normalReorder (s,w)) 0,(normalReorder (s,w)) 1) = (w 0,s) := by
    simpa only [pairPlaneEquiv,ContinuousLinearEquiv.symm_symm,coordinatePairing_apply,
      coordinateCovector,PiLp.proj_apply] using hPair
  exact ⟨congrArg Prod.fst hCoords,congrArg Prod.snd hCoords⟩

/-- The actual corner-model homeomorphism, preserving the nonnegative normal
coordinate through the genuine continuous linear norm conversion. -/
private def normalModelHomeomorph : BandModelSpace ≃ₜ HalfPlane where
  toFun z := ⟨normalReorder (z.1,z.2.1),by
    change 0 ≤ (normalReorder (z.1,z.2.1)) 0
    rw [(normalReorder_apply z.1 z.2.1).1]
    exact z.2.2⟩
  invFun y := (y.1 1,⟨oneCoordinate.symm (y.1 0),by
    change 0 ≤ (oneCoordinate.symm (y.1 0)) 0
    rw [←oneCoordinate_apply,oneCoordinate.apply_symm_apply]
    exact y.2⟩)
  left_inv z := by
    apply Prod.ext
    · change (normalReorder (z.1,z.2.1)) 1 = z.1
      exact (normalReorder_apply z.1 z.2.1).2
    · apply Subtype.ext
      change oneCoordinate.symm ((normalReorder (z.1,z.2.1)) 0) = z.2.1
      rw [(normalReorder_apply z.1 z.2.1).1,←oneCoordinate_apply]
      exact oneCoordinate.symm_apply_apply z.2.1
  right_inv y := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change (normalReorder (y.1 1,oneCoordinate.symm (y.1 0))) 0 = y.1 0
      rw [(normalReorder_apply (y.1 1) (oneCoordinate.symm (y.1 0))).1,
        ←oneCoordinate_apply,oneCoordinate.apply_symm_apply]
    · change (normalReorder (y.1 1,oneCoordinate.symm (y.1 0))) 1 = y.1 1
      exact (normalReorder_apply (y.1 1) (oneCoordinate.symm (y.1 0))).2
  continuous_toFun := by
    exact (normalReorder.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  continuous_invFun := by
    have h0 : Continuous (fun y : HalfPlane => y.1 0) := by fun_prop
    have h1 : Continuous (fun y : HalfPlane => y.1 1) := by fun_prop
    exact h1.prodMk ((oneCoordinate.symm.continuous.comp h0).subtype_mk _)

private theorem normalModelHomeomorph_model (z : BandModelSpace) :
    boundaryModel (normalModelHomeomorph z) = normalReorder (bandModel z) := by
  rfl

private theorem normalModelHomeomorph_model_symm (y : HalfPlane) :
    bandModel (normalModelHomeomorph.symm y) = normalReorder.symm (boundaryModel y) := by
  apply normalReorder.injective
  rw [←normalModelHomeomorph_model,normalModelHomeomorph.apply_symm_apply,
    normalReorder.apply_symm_apply]

/-- Genuine native smooth equivalence of the product halfspace model and the
actual Euclidean halfplane model. Smoothness uses the actual model embeddings,
so the inverse-model range/clamp guards are discharged by the native criterion. -/
def normalModelDiffeomorph :
    Diffeomorph bandModel boundaryModel BandModelSpace HalfPlane ∞ where
  toEquiv := normalModelHomeomorph.toEquiv
  contMDiff_toFun := by
    intro z
    apply contMDiffAt_iff_target.mpr
    refine ⟨normalModelHomeomorph.continuous.continuousAt,?_⟩
    simp only [mfld_simps]
    have hEq : (boundaryModel ∘ normalModelHomeomorph.toEquiv) =
        (normalReorder ∘ bandModel) := by
      funext x
      exact normalModelHomeomorph_model x
    rw [hEq]
    exact (normalReorder.contDiff.contMDiff.comp
      (ModelWithCorners.contMDiff (n := ∞) bandModel)) z
  contMDiff_invFun := by
    intro y
    apply contMDiffAt_iff.mpr
    refine ⟨normalModelHomeomorph.symm.continuous.continuousAt,?_⟩
    have hEq : EqOn
        (extChartAt bandModel (normalModelHomeomorph.toEquiv.symm y) ∘
          normalModelHomeomorph.toEquiv.symm ∘ (extChartAt boundaryModel y).symm)
        normalReorder.symm (range boundaryModel) := by
      intro x hx
      simp only [mfld_simps,Function.comp_apply]
      change bandModel (normalModelHomeomorph.symm (boundaryModel.symm x)) = normalReorder.symm x
      rw [normalModelHomeomorph_model_symm,boundaryModel.right_inv hx]
    have hy : extChartAt boundaryModel y y ∈ range boundaryModel := by
      simp only [mfld_simps]
    exact normalReorder.symm.contDiff.contDiffWithinAt.congr
      (fun _ hx => hEq hx) (hEq hy)

theorem normalModelDiffeomorph_model (z : BandModelSpace) :
    boundaryModel (normalModelDiffeomorph z) = normalReorder (bandModel z) :=
  normalModelHomeomorph_model z

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- This private output contains only the already proved concrete Flow witness
and its genuine contracts. It contains no native-band atlas or desired band
geometry certificate and is never an input to the whole existence theorem. -/
private structure GeneratedFlowData
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (a b : ℝ) where
  δ : ℝ
  N : Set (SurfaceInterior S)
  K : Set (SurfaceInterior S)
  V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q
  eI : (Level f a × ↥(Icc a b)) ≃ₜ ClosedBand f a b
  hδ : 0 < δ
  hbδ : b+δ < 1
  hN : IsOpen N
  hBandN : interiorBand f (a-δ) (b+δ) ⊆ N
  hK : IsCompact K
  hZeroV : ∀ q ∉ K, V q = 0
  hV : ContMDiff ordinaryModel ordinaryModel.tangent ∞
    (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S)))
  hNormalize : ∀ q ∈ N, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1
  hDomain : ∀ q, maximalIntegralCurveInterval V q = univ
  hIntegral : ∀ q, IsMIntegralCurve (fun t => flow V (q,t)) V
  hSmooth : ContMDiff (ordinaryModel.prod 𝓘(ℝ)) ordinaryModel ∞ (flow V)
  hBack : ContMDiff ordinaryModel ordinaryModel ∞
    (fun q => flow V (q,a-interiorFunction f q))
  hLinear : ∀ q : SurfaceInterior S, interiorFunction f q ∈ Icc a b →
    ∀ t : ℝ, interiorFunction f q+t ∈ Icc a b →
      interiorFunction f (flow V (q,t)) = interiorFunction f q+t
  heF : ∀ z : Level f a × ↥(Icc a b), (eI z).1 = flow V (z.1.1,z.2.val-a)
  heG : ∀ q : ClosedBand f a b,
    (eI.symm q).1.1 = flow V (q.1,a-interiorFunction f q.1)
  heTime : ∀ q : ClosedBand f a b, (eI.symm q).2.val = interiorFunction f q.1
  hZero : ∀ q : SurfaceInterior S, flow V (q,0) = q
  hAdd : ∀ q : SurfaceInterior S, ∀ t s : ℝ,
    flow V (q,t+s) = flow V (flow V (q,t),s)

variable [T2Space S] [CompactSpace S]

private theorem generatedFlowData_nonempty
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    Nonempty (GeneratedFlowData f a b) := by
  obtain ⟨δ,N,K,V,eI,hδ,hbδ,hN,hBandN,hK,hZeroV,hV,hNormalize,hDomain,hIntegral,
    hSmooth,hBack,hLinear,heF,heG,heTime⟩ :=
    exists_regular_band_flow f hBoundary hab hb hRegular
  let _ : IsManifold ordinaryModel 1 (SurfaceInterior S) :=
    IsManifold.of_le (n := ∞) (by norm_num)
  have hV1 : ContMDiff ordinaryModel ordinaryModel.tangent 1
      (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) :=
    hV.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  have hZero : ∀ q : SurfaceInterior S, flow V (q,0) = q := fun q =>
    maximalIntegralCurve_zero (hDomain q ▸ mem_univ 0)
  have hAdd : ∀ q : SurfaceInterior S, ∀ t s : ℝ,
      flow V (q,t+s) = flow V (flow V (q,t),s) := fun q t s =>
    TauCeti.maximalIntegralCurve_add hV1
      (hDomain q ▸ mem_univ t) (hDomain q ▸ mem_univ (t+s))
  exact ⟨⟨δ,N,K,V,eI,hδ,hbδ,hN,hBandN,hK,hZeroV,hV,hNormalize,hDomain,hIntegral,
    hSmooth,hBack,hLinear,heF,heG,heTime,hZero,hAdd⟩⟩

private def selectedFlowData
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    GeneratedFlowData f a b :=
  Classical.choice (generatedFlowData_nonempty f hBoundary hab hb hRegular)

omit [T2Space S] [CompactSpace S] in
/-- The same already complete actual curve transports the expanded central
interval through the original normalization buffer, with both signed closed
time segments supplied by the frozen scalar first-exit theorem. -/
private theorem expanded_linear
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (d : GeneratedFlowData f a b) (q : SurfaceInterior S)
    (hq : interiorFunction f q ∈ Icc (a-d.δ/2) (b+d.δ/2))
    (t : ℝ) (ht : interiorFunction f q+t ∈ Icc (a-d.δ/2) (b+d.δ/2)) :
    interiorFunction f (flow d.V (q,t)) = interiorFunction f q+t := by
  have hLeft : (a-d.δ/2)-d.δ/2 = a-d.δ := by ring
  have hRight : (b+d.δ/2)+d.δ/2 = b+d.δ := by ring
  have hBand : interiorBand f ((a-d.δ/2)-d.δ/2) ((b+d.δ/2)+d.δ/2) ⊆ d.N := by
    rw [hLeft,hRight]
    exact d.hBandN
  exact flow_value_linear f d.V d.hIntegral d.hZero (half_pos d.hδ) d.N
    hBand d.hNormalize q hq t ht

omit [T2Space S] [CompactSpace S] in
private def strip
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (d : GeneratedFlowData f a b) : TopologicalSpace.Opens (SurfaceInterior S) :=
  ⟨interiorFunction f ⁻¹' Ioo (a-d.δ/2) (b+d.δ/2),
    isOpen_Ioo.preimage (interiorFunction_contMDiff f).continuous⟩

omit [T2Space S] [CompactSpace S] in
private theorem strip_back_value
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (q : strip f d) :
    interiorFunction f (flow d.V (q.1,a-interiorFunction f q.1)) = a := by
  have hq : interiorFunction f q.1 ∈ Icc (a-d.δ/2) (b+d.δ/2) :=
    ⟨q.2.1.le,q.2.2.le⟩
  have ha : a ∈ Icc (a-d.δ/2) (b+d.δ/2) := by
    constructor <;> linarith [d.hδ]
  have hTime : interiorFunction f q.1+(a-interiorFunction f q.1) = a := by ring
  have ht : interiorFunction f q.1+(a-interiorFunction f q.1) ∈
      Icc (a-d.δ/2) (b+d.δ/2) := by rw [hTime]; exact ha
  exact (expanded_linear f d q.1 hq (a-interiorFunction f q.1) ht).trans hTime

omit [T2Space S] [CompactSpace S] in
/-- This map is typed into the actual level only on the actual open strip. -/
private def stripBack
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (q : strip f d) : Level f a :=
  ⟨flow d.V (q.1,a-interiorFunction f q.1),strip_back_value f hab d q⟩

omit [T2Space S] [CompactSpace S] in
private theorem stripBack_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f a hR
    ContMDiff ordinaryModel 𝓘(ℝ) ∞ (stripBack f hab d) := by
  let _ := nativeLevelChartedSpace f a hR
  have hAmb : ContMDiff ordinaryModel ordinaryModel ∞
      (fun q : strip f d => (stripBack f hab d q).1) :=
    d.hBack.comp (contMDiff_subtype_val (U := strip f d))
  have hCont : Continuous (stripBack f hab d) := hAmb.continuous.subtype_mk _
  exact (ContMDiff.iff_comp_isImmersionOfComplement
    (native_level_inclusion_isImmersion f a hR)).mpr ⟨hCont,hAmb⟩

omit [T2Space S] [CompactSpace S] in
private def stripTime
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (d : GeneratedFlowData f a b) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (a-d.δ/2) (b+d.δ/2),isOpen_Ioo⟩

omit [T2Space S] [CompactSpace S] in
private theorem strip_forward_value
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (z : Level f a × stripTime f d) :
    interiorFunction f (flow d.V (z.1.1,z.2.val-a)) = z.2.val := by
  have hStart : interiorFunction f z.1.1 ∈ Icc (a-d.δ/2) (b+d.δ/2) := by
    rw [z.1.2]
    constructor <;> linarith [d.hδ]
  have hTime : interiorFunction f z.1.1+(z.2.val-a) = z.2.val := by
    rw [z.1.2]
    ring
  have hEnd : interiorFunction f z.1.1+(z.2.val-a) ∈ Icc (a-d.δ/2) (b+d.δ/2) := by
    rw [hTime]
    exact ⟨z.2.2.1.le,z.2.2.2.le⟩
  exact (expanded_linear f d z.1.1 hStart (z.2.val-a) hEnd).trans hTime

omit [T2Space S] [CompactSpace S] in
private def stripForward
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (z : Level f a × stripTime f d) : strip f d :=
  ⟨flow d.V (z.1.1,z.2.val-a),by
    change interiorFunction f (flow d.V (z.1.1,z.2.val-a)) ∈ Ioo (a-d.δ/2) (b+d.δ/2)
    rw [strip_forward_value f hab d z]
    exact z.2.2⟩

omit [T2Space S] [CompactSpace S] in
private def stripInverse
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (q : strip f d) : Level f a × stripTime f d :=
  (stripBack f hab d q,⟨interiorFunction f q.1,q.2⟩)

omit [T2Space S] [CompactSpace S] in
private theorem stripInverse_forward
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) :
    LeftInverse (stripInverse f hab d) (stripForward f hab d) := by
  intro z
  apply Prod.ext
  · apply Subtype.ext
    change flow d.V (flow d.V (z.1.1,z.2.val-a),
      a-interiorFunction f (flow d.V (z.1.1,z.2.val-a))) = z.1.1
    rw [strip_forward_value f hab d z,←d.hAdd z.1.1 (z.2.val-a) (a-z.2.val)]
    have hTime : (z.2.val-a)+(a-z.2.val) = 0 := by ring
    rw [hTime,d.hZero]
  · apply Subtype.ext
    exact strip_forward_value f hab d z

omit [T2Space S] [CompactSpace S] in
private theorem stripForward_inverse
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) :
    RightInverse (stripInverse f hab d) (stripForward f hab d) := by
  intro q
  apply Subtype.ext
  change flow d.V (flow d.V (q.1,a-interiorFunction f q.1),interiorFunction f q.1-a) = q.1
  rw [←d.hAdd q.1 (a-interiorFunction f q.1) (interiorFunction f q.1-a)]
  have hTime : (a-interiorFunction f q.1)+(interiorFunction f q.1-a) = 0 := by ring
  rw [hTime,d.hZero]

omit [T2Space S] [CompactSpace S] in
private theorem stripForward_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f a hR
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) ordinaryModel ∞ (stripForward f hab d) := by
  let _ := nativeLevelChartedSpace f a hR
  have hTime : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : Level f a × stripTime f d => z.2.val-a) :=
    ((contMDiff_subtype_val (U := stripTime f d)).comp contMDiff_snd).sub contMDiff_const
  have hLevel := (native_level_inclusion_isImmersion f a hR).contMDiff
  have hAmb : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) ordinaryModel ∞
      (fun z : Level f a × stripTime f d => (stripForward f hab d z).1) :=
    d.hSmooth.comp ((hLevel.comp contMDiff_fst).prodMk hTime)
  exact (ContMDiff.subtypeVal_comp_iff (strip f d) (stripForward f hab d)).mp hAmb

omit [T2Space S] [CompactSpace S] in
private theorem stripInverse_contMDiff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f a hR
    ContMDiff ordinaryModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (stripInverse f hab d) := by
  let _ := nativeLevelChartedSpace f a hR
  have hTime : ContMDiff ordinaryModel 𝓘(ℝ) ∞
      (fun q : strip f d => (⟨interiorFunction f q.1,q.2⟩ : stripTime f d)) := by
    apply (ContMDiff.subtypeVal_comp_iff (stripTime f d) _).mp
    exact (interiorFunction_contMDiff f).comp (contMDiff_subtype_val (U := strip f d))
  exact (stripBack_contMDiff f hab d hR).prodMk hTime

omit [T2Space S] [CompactSpace S] in
/-- A whole actual open-strip product, with genuine native smoothness of both
maps. Its inverse is the actual typed Back projection and scalar value. -/
private def stripDiffeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f a hR
    Diffeomorph (𝓘(ℝ).prod 𝓘(ℝ)) ordinaryModel
      (Level f a × stripTime f d) (strip f d) ∞ := by
  let _ := nativeLevelChartedSpace f a hR
  exact {
    toFun := stripForward f hab d
    invFun := stripInverse f hab d
    left_inv := stripInverse_forward f hab d
    right_inv := stripForward_inverse f hab d
    contMDiff_toFun := stripForward_contMDiff f hab d hR
    contMDiff_invFun := stripInverse_contMDiff f hab d hR }

/-- A small private use of the genuine native open-subtype criterion. This is
used for the actual expanded interior strip and its actual open real interval;
it never treats a closed level or band as an open subtype. -/
private theorem openSubtype_partial_native
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    ContMDiffOn I I ∞ (U.openPartialHomeomorphSubtypeCoe hU)
      (U.openPartialHomeomorphSubtypeCoe hU).source ∧
    ContMDiffOn I I ∞ (U.openPartialHomeomorphSubtypeCoe hU).symm
      (U.openPartialHomeomorphSubtypeCoe hU).target := by
  let e := U.openPartialHomeomorphSubtypeCoe hU
  constructor
  · simpa only [e,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).contMDiffOn
  · intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target x).mp
    have hEq : ∀ y ∈ e.target, (Subtype.val ∘ e.symm) y = y := by
      intro y hy
      simpa only [e,Function.comp_apply,
        TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe] using e.right_inv hy
    exact contMDiffWithinAt_id.congr hEq (hEq x hx)

private def timeAffineHomeomorph (upper : Bool) (a b : ℝ) : ℝ ≃ₜ ℝ :=
  if upper then Homeomorph.pointReflection (b/2) else Homeomorph.addLeft (-a)

private theorem timeAffineHomeomorph_contMDiff (upper : Bool) (a b : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (timeAffineHomeomorph upper a b) ∧
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (timeAffineHomeomorph upper a b).symm := by
  cases upper <;> constructor
  all_goals
    simp only [timeAffineHomeomorph,Bool.false_eq_true,ite_false,ite_true]
    rw [contMDiff_iff_contDiff]
    dsimp [Homeomorph.addLeft,Homeomorph.pointReflection,Homeomorph.trans,
      Homeomorph.constVSub,Homeomorph.vaddConst]
    fun_prop

private def realNormalReorder : (ℝ × ℝ) ≃L[ℝ] Plane :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr oneCoordinate.symm).trans normalReorder

private theorem realNormalReorder_apply (s t : ℝ) :
    (realNormalReorder (s,t)) 0 = t ∧ (realNormalReorder (s,t)) 1 = s := by
  have h := normalReorder_apply s (oneCoordinate.symm t)
  simpa only [realNormalReorder,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply,ContinuousLinearEquiv.refl_apply,
    ←oneCoordinate_apply,oneCoordinate.apply_symm_apply] using h

omit [T2Space S] [CompactSpace S] in
private def stripTimeCenter
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) : stripTime f d :=
  ⟨a,by change a ∈ Ioo (a-d.δ/2) (b+d.δ/2); constructor <;> linarith [d.hδ]⟩

omit [T2Space S] [CompactSpace S] in
private def timeLocalChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (upper : Bool) :
    OpenPartialHomeomorph (stripTime f d) ℝ :=
  ((stripTime f d).openPartialHomeomorphSubtypeCoe ⟨stripTimeCenter f hab d⟩).trans
    (timeAffineHomeomorph upper a b).toOpenPartialHomeomorph

omit [T2Space S] [CompactSpace S] in
private theorem timeLocalChart_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (upper : Bool) :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (timeLocalChart f hab d upper)
      (timeLocalChart f hab d upper).source ∧
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (timeLocalChart f hab d upper).symm
      (timeLocalChart f hab d upper).target := by
  let e := (stripTime f d).openPartialHomeomorphSubtypeCoe ⟨stripTimeCenter f hab d⟩
  let h := timeAffineHomeomorph upper a b
  obtain ⟨heF,heI⟩ := openSubtype_partial_native 𝓘(ℝ) (stripTime f d) ⟨stripTimeCenter f hab d⟩
  obtain ⟨hhF,hhI⟩ := timeAffineHomeomorph_contMDiff upper a b
  constructor
  · have hF : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (h ∘ e)
        (e.source ∩ e ⁻¹' h.toOpenPartialHomeomorph.source) :=
      hhF.contMDiffOn.comp (heF.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
    simpa only [e,h,timeLocalChart,mfld_simps] using hF
  · have hI : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (e.symm ∘ h.symm)
        (h.toOpenPartialHomeomorph.target ∩ h.symm ⁻¹' e.target) :=
      heI.comp (hhI.contMDiffOn.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
    simpa only [e,h,timeLocalChart,mfld_simps] using hI

omit [T2Space S] [CompactSpace S] in
private def stripCoordinateChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (r : Level f a) (upper : Bool) :
    letI := nativeLevelChartedSpace f a hR
    OpenPartialHomeomorph (strip f d) Plane := by
  let _ := nativeLevelChartedSpace f a hR
  exact (stripDiffeomorph f hab d hR).symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (((chartAt ℝ r).prod (timeLocalChart f hab d upper)).trans
      realNormalReorder.toHomeomorph.toOpenPartialHomeomorph)

omit [T2Space S] [CompactSpace S] in
private def ambientCoordinateChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (r : Level f a) (upper : Bool) :
    letI := nativeLevelChartedSpace f a hR
    OpenPartialHomeomorph (SurfaceInterior S) Plane := by
  let _ := nativeLevelChartedSpace f a hR
  let hO : Nonempty (strip f d) := ⟨stripForward f hab d (r,stripTimeCenter f hab d)⟩
  exact ((strip f d).openPartialHomeomorphSubtypeCoe hO).symm.trans
    (stripCoordinateChart f hab d hR r upper)

omit [T2Space S] [CompactSpace S] in
private theorem productLocalChart_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (r : Level f a) (upper : Bool) :
    letI := nativeLevelChartedSpace f a hR
    let e := (chartAt ℝ r).prod (timeLocalChart f hab d upper)
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ e.symm e.target := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : IsManifold 𝓘(ℝ) ∞ (Level f a) := native_level_isManifold f a hR
  let η := chartAt ℝ r
  let τ := timeLocalChart f hab d upper
  have hηF : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ η η.source := contMDiffOn_chart
  have hηI : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ η.symm η.target := contMDiffOn_chart_symm
  obtain ⟨hτF,hτI⟩ := timeLocalChart_native f hab d upper
  constructor
  · have hF1 : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : Level f a × stripTime f d => η z.1) (η.source ×ˢ τ.source) :=
      hηF.comp contMDiff_fst.contMDiffOn (fun _ hz => hz.1)
    have hF2 : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : Level f a × stripTime f d => τ z.2) (η.source ×ˢ τ.source) :=
      hτF.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2)
    simpa only [mfld_simps] using hF1.prodMk_space hF2
  · have hI1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun z : ℝ × ℝ => η.symm z.1) (η.target ×ˢ τ.target) :=
      hηI.comp contDiff_fst.contMDiff.contMDiffOn (fun _ hz => hz.1)
    have hI2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
        (fun z : ℝ × ℝ => τ.symm z.2) (η.target ×ˢ τ.target) :=
      hτI.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
    simpa only [mfld_simps] using hI1.prodMk hI2

omit [T2Space S] [CompactSpace S] in
private theorem stripCoordinateChart_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (r : Level f a) (upper : Bool) :
    letI := nativeLevelChartedSpace f a hR
    let χ := stripCoordinateChart f hab d hR r upper
    ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target := by
  let _ := nativeLevelChartedSpace f a hR
  let σ := (stripDiffeomorph f hab d hR).symm.toHomeomorph.toOpenPartialHomeomorph
  let P := (chartAt ℝ r).prod (timeLocalChart f hab d upper)
  let L := realNormalReorder.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hPF,hPI⟩ := productLocalChart_native f hab d hR r upper
  have hEF : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) ordinaryModel ∞ (P.trans L) (P.trans L).source := by
    have hF := realNormalReorder.contDiff.contMDiff.comp_contMDiffOn hPF
    simp only [P,L,mfld_simps]
    convert hF using 1 <;> try rfl
  have hEI : ContMDiffOn ordinaryModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (P.trans L).symm (P.trans L).target := by
    have hI : ContMDiffOn ordinaryModel (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (P.symm ∘ realNormalReorder.symm) (realNormalReorder.symm ⁻¹' P.target) :=
      hPI.comp realNormalReorder.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
    simp only [P,L,mfld_simps]
    convert hI using 1 <;> try rfl
  constructor
  · have hF : ContMDiffOn ordinaryModel ordinaryModel ∞
        ((P.trans L) ∘ σ) (σ.source ∩ σ ⁻¹' (P.trans L).source) :=
      hEF.comp ((stripDiffeomorph f hab d hR).symm.contMDiff.contMDiffOn.mono
        (fun _ hx => hx.1)) (fun _ hx => hx.2)
    simpa only [stripCoordinateChart,σ,P,L,mfld_simps] using hF
  · have hI : ContMDiffOn ordinaryModel ordinaryModel ∞
        (σ.symm ∘ (P.trans L).symm)
        ((P.trans L).target ∩ (P.trans L).symm ⁻¹' σ.target) :=
      (stripDiffeomorph f hab d hR).contMDiff.contMDiffOn.comp
        (hEI.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
    simpa only [stripCoordinateChart,σ,P,L,mfld_simps] using hI

omit [T2Space S] [CompactSpace S] in
/-- Both directions are native smooth on their whole actual domains. The
ambient raw coordinate function is only used on its genuine chart source. -/
private theorem ambientCoordinateChart_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (r : Level f a) (upper : Bool) :
    letI := nativeLevelChartedSpace f a hR
    let χ := ambientCoordinateChart f hab d hR r upper
    ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
    ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target := by
  let _ := nativeLevelChartedSpace f a hR
  let hO : Nonempty (strip f d) := ⟨stripForward f hab d (r,stripTimeCenter f hab d)⟩
  let e := (strip f d).openPartialHomeomorphSubtypeCoe hO
  let c := stripCoordinateChart f hab d hR r upper
  obtain ⟨heF,heI⟩ := openSubtype_partial_native ordinaryModel (strip f d) hO
  obtain ⟨hcF,hcI⟩ := stripCoordinateChart_native f hab d hR r upper
  constructor
  · have hF : ContMDiffOn ordinaryModel ordinaryModel ∞ (c ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' c.source) :=
      hcF.comp (heI.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
    simpa only [ambientCoordinateChart,e,c,mfld_simps] using hF
  · have hI : ContMDiffOn ordinaryModel ordinaryModel ∞ (e ∘ c.symm)
        (c.target ∩ c.symm ⁻¹' e.source) :=
      heF.comp (hcI.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)
    simpa only [ambientCoordinateChart,e,c,mfld_simps] using hI

omit [T2Space S] [CompactSpace S] in
private def generatedBandChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (q : ClosedBand f a b) :
    letI := nativeLevelChartedSpace f a hR
    letI : Fact (a < b) := ⟨hab⟩
    OpenPartialHomeomorph (ClosedBand f a b) HalfPlane := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : Fact (a < b) := ⟨hab⟩
  exact d.eI.symm.toOpenPartialHomeomorph.trans
    ((chartAt BandModelSpace (d.eI.symm q)).trans
      normalModelDiffeomorph.toHomeomorph.toOpenPartialHomeomorph)

omit [T2Space S] [CompactSpace S] in
@[instance_reducible] private def generatedBandChartedSpace
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    ChartedSpace HalfPlane (ClosedBand f a b) where
  atlas := range (generatedBandChart f hab d hR)
  chartAt := generatedBandChart f hab d hR
  mem_chart_source q := by
    let _ := nativeLevelChartedSpace f a hR
    let _ : Fact (a < b) := ⟨hab⟩
    simp only [generatedBandChart,mfld_simps]
  chart_mem_atlas q := mem_range_self q

omit [T2Space S] [CompactSpace S] in
private theorem generatedBandTransition_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (p q : ClosedBand f a b) :
    let e := (generatedBandChart f hab d hR p).symm.trans
      (generatedBandChart f hab d hR q)
    ContMDiffOn boundaryModel boundaryModel ∞ e e.source := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : Fact (a < b) := ⟨hab⟩
  let _ : IsManifold 𝓘(ℝ) ∞ (Level f a) := native_level_isManifold f a hR
  let η := chartAt BandModelSpace (d.eI.symm p)
  let η' := chartAt BandModelSpace (d.eI.symm q)
  let κ := normalModelDiffeomorph
  let e := (generatedBandChart f hab d hR p).symm.trans
    (generatedBandChart f hab d hR q)
  have hηI : ContMDiffOn bandModel bandModel ∞ η.symm η.target := contMDiffOn_chart_symm
  have hηF : ContMDiffOn bandModel bandModel ∞ η' η'.source := contMDiffOn_chart
  have h1 : ContMDiffOn boundaryModel bandModel ∞ (η.symm ∘ κ.symm) e.source := by
    apply hηI.comp κ.symm.contMDiff.contMDiffOn
    intro y hy
    have hy1 := hy.1
    simp only [generatedBandChart,η,κ,mfld_simps] at hy1 ⊢
    convert hy1 using 1; rfl
  have h2 : ContMDiffOn boundaryModel bandModel ∞ (η' ∘ η.symm ∘ κ.symm) e.source := by
    apply hηF.comp h1
    intro y hy
    have hy2 := hy.2
    simp only [generatedBandChart,η,η',κ,mfld_simps] at hy2 ⊢
    rw [d.eI.symm_apply_apply] at hy2
    convert hy2 using 1 <;> try rfl
  have h3 := κ.contMDiff.comp_contMDiffOn h2
  apply h3.congr
  intro y hy
  simp only [generatedBandChart,mfld_simps]
  change κ (η' (d.eI.symm (d.eI (η.symm (κ.symm y))))) = κ (η' (η.symm (κ.symm y)))
  rw [d.eI.symm_apply_apply]

omit [T2Space S] [CompactSpace S] in
private theorem generated_band_isManifold
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := generatedBandChartedSpace f hab d hR
    IsManifold boundaryModel ∞ (ClosedBand f a b) := by
  let _ := generatedBandChartedSpace f hab d hR
  apply isManifold_of_contDiffOn boundaryModel ∞ (ClosedBand f a b)
  rintro e e' ⟨p,rfl⟩ ⟨q,rfl⟩
  let e := (generatedBandChart f hab d hR p).symm.trans
    (generatedBandChart f hab d hR q)
  have hE := generatedBandTransition_native f hab d hR p q
  have hE' : ContMDiffOn ordinaryModel boundaryModel ∞ (e ∘ boundaryModel.symm)
      (boundaryModel.symm ⁻¹' e.source ∩ range boundaryModel) :=
    hE.comp (boundaryModel.contMDiffOn_symm.mono (fun _ hx => hx.2)) (fun _ hx => hx.1)
  exact contMDiffOn_iff_contDiffOn.mp (boundaryModel.contMDiff.comp_contMDiffOn hE')

omit [T2Space S] [CompactSpace S] in
private def bandToStrip
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (d : GeneratedFlowData f a b) (q : ClosedBand f a b) : strip f d :=
  ⟨q.1,by change a-d.δ/2 < interiorFunction f q.1 ∧ interiorFunction f q.1 < b+d.δ/2
          constructor <;> linarith [q.2.1,q.2.2,d.hδ]⟩

omit [T2Space S] [CompactSpace S] in
private theorem stripBack_band
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b) (q : ClosedBand f a b) :
    stripBack f hab d (bandToStrip f d q) = (d.eI.symm q).1 := by
  apply Subtype.ext
  exact (d.heG q).symm

omit [T2Space S] [CompactSpace S] in
private theorem ambient_band_formula
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (r : Level f a) (upper : Bool) (q : ClosedBand f a b) :
    letI := nativeLevelChartedSpace f a hR
    ambientCoordinateChart f hab d hR r upper q.1 =
      realNormalReorder ((chartAt ℝ r) (d.eI.symm q).1,
        timeAffineHomeomorph upper a b (d.eI.symm q).2.val) := by
  let _ := nativeLevelChartedSpace f a hR
  let hO : Nonempty (strip f d) := ⟨stripForward f hab d (r,stripTimeCenter f hab d)⟩
  let eO := (strip f d).openPartialHomeomorphSubtypeCoe hO
  have hOInv : eO.symm q.1 = bandToStrip f d q := by
    change eO.symm (eO (bandToStrip f d q)) = bandToStrip f d q
    exact eO.left_inv (mem_univ _)
  simp only [ambientCoordinateChart,stripCoordinateChart,mfld_simps]
  change realNormalReorder ((chartAt ℝ r)
      (stripInverse f hab d (eO.symm q.1)).1,
      timeLocalChart f hab d upper (stripInverse f hab d (eO.symm q.1)).2) = _
  rw [hOInv]
  simp only [stripInverse,timeLocalChart,mfld_simps,stripBack_band,d.heTime]
  rfl

omit [T2Space S] [CompactSpace S] in
private def bandUpper
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (d : GeneratedFlowData f a b) (p : ClosedBand f a b) : Bool :=
  if (d.eI.symm p).2.val < b then false else true

omit [T2Space S] [CompactSpace S] in
private theorem ambient_band_source
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (p q : ClosedBand f a b) (hq : q ∈ (generatedBandChart f hab d hR p).source) :
    letI := nativeLevelChartedSpace f a hR
    q.1 ∈ (ambientCoordinateChart f hab d hR (d.eI.symm p).1 (bandUpper f d p)).source := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : Fact (a < b) := ⟨hab⟩
  let r := (d.eI.symm p).1
  let hO : Nonempty (strip f d) := ⟨stripForward f hab d (r,stripTimeCenter f hab d)⟩
  let eO := (strip f d).openPartialHomeomorphSubtypeCoe hO
  have hOInv : eO.symm q.1 = bandToStrip f d q := by
    change eO.symm (eO (bandToStrip f d q)) = bandToStrip f d q
    exact eO.left_inv (mem_univ _)
  have hη : (d.eI.symm q).1 ∈ (chartAt ℝ r).source := by
    simp only [generatedBandChart,mfld_simps] at hq
    exact hq.1
  simp only [ambientCoordinateChart,stripCoordinateChart,mfld_simps]
  refine ⟨(bandToStrip f d q).2,?_⟩
  change (stripBack f hab d (eO.symm q.1)) ∈ (chartAt ℝ r).source ∧
    (stripInverse f hab d (eO.symm q.1)).2 ∈ (timeLocalChart f hab d (bandUpper f d p)).source
  rw [hOInv,stripBack_band]
  exact ⟨hη,by simp only [timeLocalChart,mfld_simps]⟩

omit [T2Space S] [CompactSpace S] in
private theorem ambient_band_eqOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (p : ClosedBand f a b) :
    letI := nativeLevelChartedSpace f a hR
    EqOn (fun q : ClosedBand f a b =>
      ambientCoordinateChart f hab d hR (d.eI.symm p).1 (bandUpper f d p) q.1)
      (fun q => boundaryModel (generatedBandChart f hab d hR p q))
      (generatedBandChart f hab d hR p).source := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : Fact (a < b) := ⟨hab⟩
  intro q hq
  dsimp only
  rw [ambient_band_formula]
  change realNormalReorder _ = boundaryModel (normalModelDiffeomorph
    ((chartAt ℝ (d.eI.symm p).1) (d.eI.symm q).1,
      (chartAt (EuclideanHalfSpace 1) (d.eI.symm p).2) (d.eI.symm q).2))
  rw [normalModelDiffeomorph_model]
  change realNormalReorder ((chartAt ℝ (d.eI.symm p).1) (d.eI.symm q).1,
      timeAffineHomeomorph (bandUpper f d p) a b (d.eI.symm q).2.val) =
    normalReorder ((chartAt ℝ (d.eI.symm p).1) (d.eI.symm q).1,
      ((chartAt (EuclideanHalfSpace 1) (d.eI.symm p).2) (d.eI.symm q).2).val)
  apply pairPlaneEquiv.symm.injective
  change ((realNormalReorder _) 0,(realNormalReorder _) 1) =
    ((normalReorder _) 0,(normalReorder _) 1)
  apply Prod.ext
  · rw [(realNormalReorder_apply _ _).1,(normalReorder_apply _ _).1]
    by_cases ht : (d.eI.symm p).2.val < b
    · simp only [bandUpper,ht,ite_true,Icc_chartedSpaceChartAt,timeAffineHomeomorph,
        Bool.false_eq_true,ite_false,IccLeftChart_apply]
      change -(a) + (d.eI.symm q).2.val = (d.eI.symm q).2.val-a
      ring
    · simp only [bandUpper,ht,ite_false,Icc_chartedSpaceChartAt,timeAffineHomeomorph,
        ite_true,IccRightChart_apply]
      dsimp [Homeomorph.pointReflection,Homeomorph.trans,Homeomorph.constVSub,Homeomorph.vaddConst]
      ring
  · rw [(realNormalReorder_apply _ _).2,(normalReorder_apply _ _).2]

omit [T2Space S] [CompactSpace S] in
/-- The actual ambient chart and the generated band chart exhibit the inclusion
as an identity slice with zero-dimensional complement. -/
private theorem generated_band_inclusion_isImmersion
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := generatedBandChartedSpace f hab d hR
    IsImmersionOfComplement Unit boundaryModel ordinaryModel ∞
      (Subtype.val : ClosedBand f a b → SurfaceInterior S) := by
  let _ := nativeLevelChartedSpace f a hR
  let _ := generatedBandChartedSpace f hab d hR
  let _ : IsManifold boundaryModel ∞ (ClosedBand f a b) := generated_band_isManifold f hab d hR
  intro p
  let α := generatedBandChart f hab d hR p
  let χ := ambientCoordinateChart f hab d hR (d.eI.symm p).1 (bandUpper f d p)
  have hpα : p ∈ α.source := mem_chart_source HalfPlane p
  have hpχ : p.1 ∈ χ.source := ambient_band_source f hab d hR p p hpα
  have hαM : α ∈ IsManifold.maximalAtlas boundaryModel ∞ (ClosedBand f a b) :=
    IsManifold.chart_mem_maximalAtlas p
  obtain ⟨hχF,hχI⟩ := ambientCoordinateChart_native f hab d hR (d.eI.symm p).1 (bandUpper f d p)
  have hχM : χ ∈ IsManifold.maximalAtlas ordinaryModel ∞ (SurfaceInterior S) :=
    χ.mem_maximalAtlas_of_contMDiffOn hχF hχI
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ Plane Unit) α χ hpα hpχ hαM hχM
  intro x hx
  have hy : boundaryModel.symm x ∈ α.target := hx.2
  have hz : α.symm (boundaryModel.symm x) ∈ α.source := α.map_target hy
  have hEq := ambient_band_eqOn f hab d hR p hz
  change χ (α.symm (boundaryModel.symm x)).1 = x
  change χ (α.symm (boundaryModel.symm x)).1 = boundaryModel (α (α.symm (boundaryModel.symm x))) at hEq
  have hxR : x ∈ range boundaryModel := by simpa only [boundaryModel.target_eq] using hx.1
  rw [α.right_inv hy,boundaryModel.right_inv hxR] at hEq
  exact hEq

omit [T2Space S] [CompactSpace S] in
private theorem generated_product_homeomorph_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f a hR
    letI : Fact (a < b) := ⟨hab⟩
    letI := generatedBandChartedSpace f hab d hR
    ContMDiff bandModel boundaryModel ∞ d.eI ∧
      ContMDiff boundaryModel bandModel ∞ d.eI.symm := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := generatedBandChartedSpace f hab d hR
  let _ : IsManifold 𝓘(ℝ) ∞ (Level f a) := native_level_isManifold f a hR
  let _ : IsManifold boundaryModel ∞ (ClosedBand f a b) := generated_band_isManifold f hab d hR
  have hBand := generated_band_inclusion_isImmersion f hab d hR
  have hLevel := native_level_inclusion_isImmersion f a hR
  constructor
  · apply (ContMDiff.iff_comp_isImmersionOfComplement hBand).mpr
    refine ⟨d.eI.continuous,?_⟩
    have hTime : ContMDiff bandModel 𝓘(ℝ) ∞
        (fun z : Level f a × ↥(Icc a b) => z.2.val-a) :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).sub contMDiff_const
    have hAmb := d.hSmooth.comp ((hLevel.contMDiff.comp contMDiff_fst).prodMk hTime)
    have hEq : (Subtype.val ∘ d.eI) =
        (fun z : Level f a × ↥(Icc a b) => flow d.V (z.1.1,z.2.val-a)) := by
      funext z
      exact d.heF z
    rw [hEq]
    exact hAmb
  · have hFirst : ContMDiff boundaryModel 𝓘(ℝ) ∞
        (fun q : ClosedBand f a b => (d.eI.symm q).1) := by
      apply (ContMDiff.iff_comp_isImmersionOfComplement hLevel).mpr
      refine ⟨continuous_fst.comp d.eI.symm.continuous,?_⟩
      have hEq : (Subtype.val ∘ (fun q : ClosedBand f a b => (d.eI.symm q).1)) =
          (fun q => flow d.V (q.1,a-interiorFunction f q.1)) := by
        funext q
        exact d.heG q
      rw [hEq]
      exact d.hBack.comp hBand.contMDiff
    have hSecond : ContMDiff boundaryModel (𝓡∂ 1) ∞
        (fun q : ClosedBand f a b => (d.eI.symm q).2) := by
      apply contMDiff_iff_comp_subtypeVal_Icc.mpr
      refine ⟨continuous_snd.comp d.eI.symm.continuous,?_⟩
      have hEq : ((fun z : Icc a b => z.val) ∘ (fun q : ClosedBand f a b => (d.eI.symm q).2)) =
          (fun q => interiorFunction f q.1) := by
        funext q
        exact d.heTime q
      rw [hEq]
      exact (interiorFunction_contMDiff f).comp hBand.contMDiff
    exact hFirst.prodMk hSecond

omit [T2Space S] [CompactSpace S] in
private theorem generated_band_boundary_iff
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ}
    (hab : a < b) (d : GeneratedFlowData f a b)
    (hR : ∀ p : SurfaceInterior S, interiorFunction f p = a → ¬IsCritical f (p : S))
    (p : ClosedBand f a b) :
    letI := generatedBandChartedSpace f hab d hR
    boundaryModel.IsBoundaryPoint p ↔ interiorFunction f p.1 = a ∨ interiorFunction f p.1 = b := by
  let _ := nativeLevelChartedSpace f a hR
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := generatedBandChartedSpace f hab d hR
  rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (boundaryModel (generatedBandChart f hab d hR p p)) 0 ↔ _
  change 0 = (boundaryModel (normalModelDiffeomorph
    ((chartAt ℝ (d.eI.symm p).1) (d.eI.symm p).1,
      (chartAt (EuclideanHalfSpace 1) (d.eI.symm p).2) (d.eI.symm p).2))) 0 ↔ _
  rw [normalModelDiffeomorph_model]
  change 0 = (normalReorder (_,((chartAt (EuclideanHalfSpace 1) (d.eI.symm p).2)
    (d.eI.symm p).2).val)) 0 ↔ _
  rw [(normalReorder_apply _ _).1,←d.heTime p]
  by_cases ht : (d.eI.symm p).2.val < b
  · simp only [Icc_chartedSpaceChartAt,ht,ite_true,IccLeftChart_apply]
    change 0 = (d.eI.symm p).2.val-a ↔ (d.eI.symm p).2.val = a ∨ (d.eI.symm p).2.val = b
    constructor
    · intro he; left; linarith
    · rintro (he | he) <;> linarith
  · simp only [Icc_chartedSpaceChartAt,ht,ite_false,IccRightChart_apply]
    change 0 = b-(d.eI.symm p).2.val ↔ (d.eI.symm p).2.val = a ∨ (d.eI.symm p).2.val = b
    constructor
    · intro he; right; linarith
    · rintro (he | he) <;> linarith

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
/-- Actual band regularity includes its left level. -/
theorem left_level_regular
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) {a b : ℝ} (hab : a < b)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    ∀ p : S, f p = a → ¬IsCritical f p := by
  intro p hp
  apply hRegular p
  rw [hp]
  exact ⟨le_rfl,hab.le⟩

/-- The generated atlas uses the unchanged closed-band subtype topology and
one actual chosen Flow witness. No atlas or immersion is an input certificate. -/
@[instance_reducible] def nativeClosedBandChartedSpace
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    ChartedSpace HalfPlane (ClosedBand f a b) :=
  generatedBandChartedSpace f hab (selectedFlowData f hBoundary hab hb hRegular)
    (fun p hp => left_level_regular f hab hRegular (p : S) hp)

/-- Each actual preferred band chart is compatible with an actual ordinary
ambient chart, including its whole actual target inverse. -/
theorem native_band_ambient_chart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    ∀ q : ClosedBand f a b,
      let α := chartAt HalfPlane q
      ∃ χ : OpenPartialHomeomorph (SurfaceInterior S) Plane,
        q.1 ∈ χ.source ∧
        ContMDiffOn ordinaryModel ordinaryModel ∞ χ χ.source ∧
        ContMDiffOn ordinaryModel ordinaryModel ∞ χ.symm χ.target ∧
        (∀ r ∈ α.source, r.1 ∈ χ.source ∧ χ r.1 = boundaryModel (α r)) ∧
        (∀ y ∈ α.target, boundaryModel y ∈ χ.target ∧
          (α.symm y).1 = χ.symm (boundaryModel y)) := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hR := fun (p : SurfaceInterior S) hp => left_level_regular f hab hRegular (p : S) hp
  let _ := nativeLevelChartedSpace f a hR
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  intro q
  let α := generatedBandChart f hab d hR q
  let χ := ambientCoordinateChart f hab d hR (d.eI.symm q).1 (bandUpper f d q)
  have hF := ambient_band_eqOn f hab d hR q
  have hS := ambient_band_source f hab d hR q
  obtain ⟨hχF,hχI⟩ := ambientCoordinateChart_native f hab d hR (d.eI.symm q).1 (bandUpper f d q)
  refine ⟨χ,hS q (mem_chart_source HalfPlane q),hχF,hχI,?_,?_⟩
  · exact fun r hr => ⟨hS r hr,hF hr⟩
  · intro y hy
    have hr : α.symm y ∈ α.source := α.map_target hy
    have he : χ (α.symm y).1 = boundaryModel y := by
      have he0 := hF hr
      change χ (α.symm y).1 = boundaryModel (α (α.symm y)) at he0
      rw [α.right_inv hy] at he0
      exact he0
    have hyχ : boundaryModel y ∈ χ.target := he ▸ χ.map_source (hS _ hr)
    refine ⟨hyχ,?_⟩
    change (α.symm y).1 = χ.symm (boundaryModel y)
    rw [←he,χ.left_inv (hS _ hr)]

private def originalBandChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p)
    (q : OriginalBand f a b) : OpenPartialHomeomorph (OriginalBand f a b) HalfPlane :=
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  eB.toOpenPartialHomeomorph.trans
    (generatedBandChart f hab (selectedFlowData f hBoundary hab hb hRegular)
      (fun p hp => left_level_regular f hab hRegular (p : S) hp) (eB q))

/-- Genuine original band charts use the actual original/interior homeomorphism,
retaining the original subtype topology. -/
@[instance_reducible] def nativeOriginalBandChartedSpace
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    ChartedSpace HalfPlane (OriginalBand f a b) where
  atlas := range (originalBandChart f hBoundary hab hb hRegular)
  chartAt := originalBandChart f hBoundary hab hb hRegular
  mem_chart_source q := by
    let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
    change q ∈ univ ∧ eB q ∈ (chartAt HalfPlane (eB q)).source
    exact ⟨mem_univ q,mem_chart_source HalfPlane (eB q)⟩
  chart_mem_atlas q := mem_range_self q

private theorem native_original_band_isManifold
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    IsManifold boundaryModel ∞ (OriginalBand f a b) := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hR := fun (p : SurfaceInterior S) hp => left_level_regular f hab hRegular (p : S) hp
  let _ := nativeLevelChartedSpace f a hR
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  apply isManifold_of_contDiffOn boundaryModel ∞ (OriginalBand f a b)
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let α := generatedBandChart f hab d hR (eB p)
  let α' := generatedBandChart f hab d hR (eB q)
  let e := (originalBandChart f hBoundary hab hb hRegular p).symm.trans
    (originalBandChart f hBoundary hab hb hRegular q)
  have hαI : ContMDiffOn boundaryModel boundaryModel ∞ α.symm α.target := by
    let _ : IsManifold boundaryModel ∞ (ClosedBand f a b) := generated_band_isManifold f hab d hR
    exact contMDiffOn_chart_symm
  have hαF : ContMDiffOn boundaryModel boundaryModel ∞ α' α'.source := by
    let _ : IsManifold boundaryModel ∞ (ClosedBand f a b) := generated_band_isManifold f hab d hR
    exact contMDiffOn_chart
  have h1 : ContMDiffOn boundaryModel boundaryModel ∞ α.symm e.source := by
    apply hαI.mono
    intro y hy
    simpa only [e,originalBandChart,α,eB,mfld_simps] using hy.1
  have h2 : ContMDiffOn boundaryModel boundaryModel ∞ (α' ∘ α.symm) e.source := by
    apply hαF.comp h1
    intro y hy
    have hy2 := hy.2
    simp only [originalBandChart,mfld_simps] at hy2
    change eB (eB.symm (α.symm y)) ∈ α'.source at hy2
    rw [eB.apply_symm_apply] at hy2
    exact hy2
  have hE : ContMDiffOn boundaryModel boundaryModel ∞ e e.source := by
    apply h2.congr
    intro y hy
    simp only [mfld_simps]
    change α' (eB (eB.symm (α.symm y))) = α' (α.symm y)
    rw [eB.apply_symm_apply]
  have hE' : ContMDiffOn ordinaryModel boundaryModel ∞ (e ∘ boundaryModel.symm)
      (boundaryModel.symm ⁻¹' e.source ∩ range boundaryModel) :=
    hE.comp (boundaryModel.contMDiffOn_symm.mono (fun _ hx => hx.2)) (fun _ hx => hx.1)
  exact contMDiffOn_iff_contDiffOn.mp (boundaryModel.contMDiff.comp_contMDiffOn hE')

private theorem original_band_homeomorph_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    ContMDiff boundaryModel boundaryModel ∞ (originalBandInteriorHomeomorph f hBoundary (a := a) hb) ∧
      ContMDiff boundaryModel boundaryModel ∞ (originalBandInteriorHomeomorph f hBoundary (a := a) hb).symm := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hR := fun (p : SurfaceInterior S) hp => left_level_regular f hab hRegular (p : S) hp
  let _ := nativeLevelChartedSpace f a hR
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  let _ : IsManifold boundaryModel ∞ (ClosedBand f a b) := generated_band_isManifold f hab d hR
  let _ : IsManifold boundaryModel ∞ (OriginalBand f a b) := native_original_band_isManifold f hBoundary hab hb hRegular
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  constructor
  · intro p
    apply contMDiffAt_iff.mpr
    refine ⟨eB.continuous.continuousAt,?_⟩
    let α := generatedBandChart f hab d hR (eB p)
    have hpα : eB p ∈ α.source := mem_chart_source HalfPlane _
    have hEt : (fun x : Plane => extChartAt boundaryModel (eB p)
        (eB ((extChartAt boundaryModel p).symm x))) =ᶠ[𝓝[range boundaryModel] (α.extend boundaryModel (eB p))] id := by
      filter_upwards [α.extend_target_mem_nhdsWithin hpα] with x hx
      change boundaryModel (α (eB (eB.symm (α.symm (boundaryModel.symm x))))) = x
      rw [eB.apply_symm_apply]
      exact (α.extend boundaryModel).right_inv hx
    exact contDiffWithinAt_id.congr_of_eventuallyEq_of_mem hEt (by simp only [mfld_simps])
  · intro q
    apply contMDiffAt_iff.mpr
    refine ⟨eB.symm.continuous.continuousAt,?_⟩
    let α := generatedBandChart f hab d hR q
    have hqα : q ∈ α.source := mem_chart_source HalfPlane q
    have hEt : (fun x : Plane => extChartAt boundaryModel (eB.symm q)
        (eB.symm ((extChartAt boundaryModel q).symm x))) =ᶠ[𝓝[range boundaryModel] (α.extend boundaryModel q)] id := by
      filter_upwards [α.extend_target_mem_nhdsWithin hqα] with x hx
      change boundaryModel (generatedBandChart f hab d hR (eB (eB.symm q))
        (eB (eB.symm (α.symm (boundaryModel.symm x))))) = x
      rw [eB.apply_symm_apply,eB.apply_symm_apply]
      exact (α.extend boundaryModel).right_inv hx
    exact contDiffWithinAt_id.congr_of_eventuallyEq_of_mem hEt (by simp only [mfld_simps])

/-- The concrete native interior-band product uses the literal selected eI as
its underlying whole homeomorphism. -/
def nativeInteriorBandDiffeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI : Fact (a < b) := ⟨hab⟩
    let hRa := left_level_regular f hab hRegular
    letI := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    Diffeomorph bandModel boundaryModel (Level f a × ↥(Icc a b)) (ClosedBand f a b) ∞ := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hR := fun (p : SurfaceInterior S) hp => left_level_regular f hab hRegular (p : S) hp
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := nativeLevelChartedSpace f a hR
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  obtain ⟨hF,hI⟩ := generated_product_homeomorph_native f hab d hR
  exact {d.eI.toEquiv with contMDiff_toFun := hF,contMDiff_invFun := hI}

private def originalBandInteriorDiffeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    Diffeomorph boundaryModel boundaryModel (OriginalBand f a b) (ClosedBand f a b) ∞ := by
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  obtain ⟨hF,hI⟩ := original_band_homeomorph_native f hBoundary hab hb hRegular
  exact {(originalBandInteriorHomeomorph f hBoundary (a := a) hb).toEquiv with
    contMDiff_toFun := hF,contMDiff_invFun := hI}

/-- The original product uses the already native original-level transport and
the generated actual band transport; its underlying map is unchanged. -/
def nativeOriginalBandDiffeomorph
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI : Fact (a < b) := ⟨hab⟩
    let hRa := left_level_regular f hab hRegular
    letI := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
    letI := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    Diffeomorph bandModel boundaryModel (OriginalLevel f a × ↥(Icc a b)) (OriginalBand f a b) ∞ := by
  let hRa := left_level_regular f hab hRegular
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
  let _ := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  let hL := (original_regular_level_geometry f hBoundary a (hab.trans hb) hRa).2.2.2
  let dL := Classical.choose hL
  exact ((dL.prodCongr (Diffeomorph.refl (𝓡∂ 1) ↥(Icc a b) ∞)).trans
    (nativeInteriorBandDiffeomorph f hBoundary hab hb hRegular)).trans
    (originalBandInteriorDiffeomorph f hBoundary hab hb hRegular).symm

private theorem native_original_product_homeomorph_eq
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI : Fact (a < b) := ⟨hab⟩
    let hRa := left_level_regular f hab hRegular
    letI := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
    letI := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    (nativeOriginalBandDiffeomorph f hBoundary hab hb hRegular).toHomeomorph =
      (((originalLevelInteriorHomeomorph f hBoundary (hab.trans hb)).prodCongr
        (Homeomorph.refl ↥(Icc a b))).trans
          (selectedFlowData f hBoundary hab hb hRegular).eI).trans
        (originalBandInteriorHomeomorph f hBoundary (a := a) hb).symm := by
  let hRa := left_level_regular f hab hRegular
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
  let _ := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  let hL := (original_regular_level_geometry f hBoundary a (hab.trans hb) hRa).2.2.2
  let dL := Classical.choose hL
  have hdL : dL.toHomeomorph = originalLevelInteriorHomeomorph f hBoundary (hab.trans hb) :=
    Classical.choose_spec hL
  ext z
  change ((originalBandInteriorHomeomorph f hBoundary (a := a) hb).symm
    ((selectedFlowData f hBoundary hab hb hRegular).eI (dL z.1,z.2))).1 = _
  have hz : dL z.1 = originalLevelInteriorHomeomorph f hBoundary (hab.trans hb) z.1 :=
    congrArg (fun e => e z.1) hdL
  rw [hz]
  rfl

omit [IsManifold boundaryModel ∞ S] [T2Space S] in
/-- Both actual band carriers are compact. Only the actual closed original
band is declared compact; the whole intrinsic interior is never so declared. -/
theorem compact_native_band
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hb : b < 1) :
    IsCompact (univ : Set (OriginalBand f a b)) ∧ IsCompact (univ : Set (ClosedBand f a b)) := by
  have hClosed : IsClosed {p : S | f p ∈ Icc a b} := isClosed_Icc.preimage f.contMDiff.continuous
  let _ : CompactSpace (OriginalBand f a b) := isCompact_iff_compactSpace.mp hClosed.isCompact
  have hO : IsCompact (univ : Set (OriginalBand f a b)) := isCompact_univ
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  have hI := hO.image eB.continuous
  rw [image_univ_of_surjective eB.surjective] at hI
  exact ⟨hO,hI⟩

/-- Generated native geometry on the whole actual band, with actual ambient
compatibility and exact intrinsic endpoint boundary. Empty carriers are allowed. -/
theorem native_band_geometry
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    IsManifold boundaryModel ∞ (ClosedBand f a b) ∧
    IsManifold boundaryModel ∞ (OriginalBand f a b) ∧
    IsImmersionOfComplement Unit boundaryModel ordinaryModel ∞
      (Subtype.val : ClosedBand f a b → SurfaceInterior S) ∧
    ContMDiff boundaryModel boundaryModel ∞ (Subtype.val : OriginalBand f a b → S) ∧
    Topology.IsEmbedding (Subtype.val : OriginalBand f a b → S) ∧
    IsCompact (univ : Set (OriginalBand f a b)) ∧
    IsCompact (univ : Set (ClosedBand f a b)) ∧
    (∀ q : ClosedBand f a b, boundaryModel.IsBoundaryPoint q ↔
      interiorFunction f q.1 = a ∨ interiorFunction f q.1 = b) ∧
    (∀ q : OriginalBand f a b, boundaryModel.IsBoundaryPoint q ↔ f q.1 = a ∨ f q.1 = b) := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hR := fun (p : SurfaceInterior S) hp => left_level_regular f hab hRegular (p : S) hp
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  have hI := generated_band_isManifold f hab d hR
  have hO := native_original_band_isManifold f hBoundary hab hb hRegular
  have hInc := generated_band_inclusion_isImmersion f hab d hR
  obtain ⟨hBF,hBI⟩ := original_band_homeomorph_native f hBoundary hab hb hRegular
  obtain ⟨hCO,hCI⟩ := compact_native_band f hBoundary (a := a) hb
  refine ⟨hI,hO,hInc,?_,Topology.IsEmbedding.subtypeVal,hCO,hCI,?_,?_⟩
  · exact interior_inclusion_contMDiff.comp (hInc.contMDiff.comp hBF)
  · exact generated_band_boundary_iff f hab d hR
  · intro q
    let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
    change boundaryModel.IsBoundaryPoint (eB q) ↔ f q.1 = a ∨ f q.1 = b
    exact generated_band_boundary_iff f hab d hR (eB q)

/-- Actual complementary immersion discharges lifting for arbitrary native
source models; no band atlas or lift certificate is assumed. -/
theorem native_band_lift_contMDiff_iff
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {M : Type z} [TopologicalSpace M] [ChartedSpace H M]
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) (h : M → ClosedBand f a b) :
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    ContMDiff J boundaryModel ∞ h ↔ Continuous h ∧
      ContMDiff J ordinaryModel ∞ (fun x : M => (h x).1) := by
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hR := fun (p : SurfaceInterior S) hp => left_level_regular f hab hRegular (p : S) hp
  exact ContMDiff.iff_comp_isImmersionOfComplement (generated_band_inclusion_isImmersion f hab d hR)

/-- All actual native band geometry and the whole product are generated from
the raw actual compact-surface, scalar boundary, and regular-band assumptions. -/
theorem exists_actual_native_band_product
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    letI : Fact (a < b) := ⟨hab⟩
    let hRa := left_level_regular f hab hRegular
    letI := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
    letI := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
    letI := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
    letI := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
    ∃ (δ : ℝ) (N K : Set (SurfaceInterior S))
      (V : (q : SurfaceInterior S) → TangentSpace ordinaryModel q)
      (eI : (Level f a × ↥(Icc a b)) ≃ₜ ClosedBand f a b)
      (dI : Diffeomorph bandModel boundaryModel
        (Level f a × ↥(Icc a b)) (ClosedBand f a b) ∞)
      (dO : Diffeomorph bandModel boundaryModel
        (OriginalLevel f a × ↥(Icc a b)) (OriginalBand f a b) ∞),
      0 < δ ∧ b+δ < 1 ∧ IsOpen N ∧
      interiorBand f (a-δ) (b+δ) ⊆ N ∧ IsCompact K ∧
      (∀ q ∉ K, V q = 0) ∧
      ContMDiff ordinaryModel ordinaryModel.tangent ∞
        (fun q => (⟨q,V q⟩ : TangentBundle ordinaryModel (SurfaceInterior S))) ∧
      (∀ q ∈ N, mvfderiv ordinaryModel (interiorFunction f) q (V q) = 1) ∧
      (∀ q, maximalIntegralCurveInterval V q = univ) ∧
      (∀ q, IsMIntegralCurve (fun t => flow V (q,t)) V) ∧
      ContMDiff (ordinaryModel.prod 𝓘(ℝ)) ordinaryModel ∞ (flow V) ∧
      (∀ q, flow V (q,0) = q) ∧
      (∀ q, ∀ t s : ℝ, flow V (q,t+s) = flow V (flow V (q,t),s)) ∧
      (∀ q : SurfaceInterior S,
        interiorFunction f q ∈ Icc (a-δ/2) (b+δ/2) →
        ∀ t : ℝ, interiorFunction f q+t ∈ Icc (a-δ/2) (b+δ/2) →
          interiorFunction f (flow V (q,t)) = interiorFunction f q+t) ∧
      dI.toHomeomorph = eI ∧
      dO.toHomeomorph =
        (((originalLevelInteriorHomeomorph f hBoundary (hab.trans hb)).prodCongr
          (Homeomorph.refl ↥(Icc a b))).trans eI).trans
          (originalBandInteriorHomeomorph f hBoundary (a := a) hb).symm ∧
      (∀ z : Level f a × ↥(Icc a b),
        (dI z).1 = flow V (z.1.1,z.2.val-a)) ∧
      (∀ q : ClosedBand f a b,
        (dI.symm q).1.1 = flow V (q.1,a-interiorFunction f q.1)) ∧
      (∀ q : ClosedBand f a b, (dI.symm q).2.val = interiorFunction f q.1) ∧
      (∀ z : OriginalLevel f a × ↥(Icc a b),
        (dO z).1 = (flow V
          ((originalLevelInteriorHomeomorph f hBoundary (hab.trans hb) z.1).1,
            z.2.val-a) : S)) ∧
      (∀ q : OriginalBand f a b,
        (dO.symm q).1.1 = (flow V
          ((originalBandInteriorHomeomorph f hBoundary (a := a) hb q).1,
            a-f q.1) : S)) ∧
      (∀ q : OriginalBand f a b, (dO.symm q).2.val = f q.1) := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let hRa := left_level_regular f hab hRegular
  let _ : Fact (a < b) := ⟨hab⟩
  let _ := nativeLevelChartedSpace f a (fun p hp => hRa (p : S) hp)
  let _ := nativeOriginalLevelChartedSpace f hBoundary a (hab.trans hb) hRa
  let _ := nativeClosedBandChartedSpace f hBoundary hab hb hRegular
  let _ := nativeOriginalBandChartedSpace f hBoundary hab hb hRegular
  let dI := nativeInteriorBandDiffeomorph f hBoundary hab hb hRegular
  let dO := nativeOriginalBandDiffeomorph f hBoundary hab hb hRegular
  let eL := originalLevelInteriorHomeomorph f hBoundary (hab.trans hb)
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  have hdO := native_original_product_homeomorph_eq f hBoundary hab hb hRegular
  have hOapply : ∀ z : OriginalLevel f a × ↥(Icc a b),
      dO z = eB.symm (d.eI (eL z.1,z.2)) := fun z =>
    congrArg (fun e => e z) hdO
  have hOinv : ∀ q : OriginalBand f a b,
      dO.symm q = (eL.symm (d.eI.symm (eB q)).1,(d.eI.symm (eB q)).2) := fun q =>
    congrArg (fun e => e.symm q) hdO
  refine ⟨d.δ,d.N,d.K,d.V,d.eI,dI,dO,d.hδ,d.hbδ,d.hN,d.hBandN,d.hK,d.hZeroV,
    d.hV,d.hNormalize,d.hDomain,d.hIntegral,d.hSmooth,d.hZero,d.hAdd,?_,?_,hdO,
    d.heF,d.heG,d.heTime,?_,?_,?_⟩
  · exact expanded_linear f d
  · ext z
    rfl
  · intro z
    rw [hOapply z]
    exact congrArg (Subtype.val : SurfaceInterior S → S) (d.heF (eL z.1,z.2))
  · intro q
    rw [hOinv q]
    exact congrArg (Subtype.val : SurfaceInterior S → S) (d.heG (eB q))
  · intro q
    rw [hOinv q]
    exact d.heTime (eB q)

/-- Empty cases use the same actual generated product inverse. No Nonempty
hypothesis is required to construct any chart, flow or diffeomorphism. -/
theorem empty_native_level_iff_empty_native_band
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hRegular : ∀ p : S, f p ∈ Icc a b → ¬IsCritical f p) :
    IsEmpty (OriginalLevel f a) ↔ IsEmpty (OriginalBand f a b) := by
  let d := selectedFlowData f hBoundary hab hb hRegular
  let eL := originalLevelInteriorHomeomorph f hBoundary (hab.trans hb)
  let eB := originalBandInteriorHomeomorph f hBoundary (a := a) hb
  let e := ((eL.prodCongr (Homeomorph.refl ↥(Icc a b))).trans d.eI).trans eB.symm
  constructor
  · intro hEmpty
    let _ := hEmpty
    exact ⟨fun q => isEmptyElim (e.symm q).1⟩
  · intro hEmpty
    let _ := hEmpty
    exact ⟨fun p => isEmptyElim (e (p,⟨a,le_rfl,hab.le⟩))⟩

end KnotHolonomy.Geometry.SurfaceNativeBandProduct
