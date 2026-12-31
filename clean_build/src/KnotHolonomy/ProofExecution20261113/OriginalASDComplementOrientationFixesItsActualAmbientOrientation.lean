import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAtlasPreservesItsActualAmbientOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation

open Function Module
open scoped _root_.Topology

open private complement_inclusion_has_invertible_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem actual_surface_complement_dense {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (M : ASDGeometry.MetricData G)
    (hCover : ∀ s : Completion.Surface d,
      Completion.surfaceMap d s ∈ (M.normalCharts s).chart.target) :
    Dense (range (Completion.surfaceMap d))ᶜ := by
  classical
  let coord : Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2
  let N := coord.toLinearMap.ker
  have hProper : N ≠ ⊤ := by
    intro h
    have hMem : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ N := by
      rw [h]
      exact Submodule.mem_top
    have hZero := LinearMap.mem_ker.mp hMem
    change coord (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 at hZero
    simp [coord, PiLp.proj_apply] at hZero
  have hDense : Dense (N : Set (Model 4))ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra h
    exact hProper (N.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h))
  apply dense_iff_inter_open.mpr
  intro U hU hNonempty
  obtain ⟨p, hp⟩ := hNonempty
  by_cases hSurface : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨s, rfl⟩ := hSurface
    let C := M.normalCharts s
    let c := C.chart
    let V := c.source ∩ c ⁻¹' U
    have hV : IsOpen V := c.continuousOn.isOpen_inter_preimage c.open_source hU
    have hPre : c.symm (Completion.surfaceMap d s) ∈ V := by
      refine ⟨c.map_target (hCover s), ?_⟩
      change c (c.symm (Completion.surfaceMap d s)) ∈ U
      rw [c.right_inv (hCover s)]
      exact hp
    obtain ⟨z, hzV, hzOff⟩ := hDense.inter_open_nonempty V hV ⟨_, hPre⟩
    refine ⟨c z, hzV.2, ?_⟩
    intro hOn
    apply hzOff
    apply LinearMap.mem_ker.mpr
    change z 2 = 0
    exact ((C.surface_iff z hzV.1).mp hOn).1
  · exact ⟨p, hp, hSurface⟩

private theorem target_subset_closure_of_dense_inverse {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (c : PartialEquiv X Y)
    (hc : IsOpen c.source) (hCont : ContinuousOn c c.source)
    {S : Set X} (hDense : Dense S) :
    c.target ⊆ closure (c.target ∩ c.symm ⁻¹' S) := by
  intro y hy
  apply mem_closure_iff.mpr
  intro U hU hUy
  let V := c.source ∩ c ⁻¹' U
  have hV : IsOpen V := hCont.isOpen_inter_preimage hc hU
  have hPre : c.symm y ∈ V := by
    refine ⟨c.map_target hy, ?_⟩
    change c (c.symm y) ∈ U
    rwa [c.right_inv hy]
  obtain ⟨x, hxV, hxS⟩ := hDense.inter_open_nonempty V hV ⟨_, hPre⟩
  refine ⟨c x, hxV.2, c.map_source hxV.1, ?_⟩
  change c.symm (c x) ∈ S
  rwa [c.left_inv hxV.1]

/-- Equality of the actual complement orientations fixes the smooth ambient
top forms on the entire physical completion. -/
theorem the_same_complement_orientation_fixes_the_actual_ambient_orientation :
  ∀ (K : Representative) (d : ImmersedDisk K) (G G' : Completion.Geometry d)
    (M : ASDGeometry.MetricData G),
    let W := Completion.Ambient d
    let A := G.ambientCharts
    let B := G'.ambientCharts
    let P := ASDGeometry.Complement G
    let P' := ASDGeometry.Complement G'
    let Z := Model 4
    let dAmb := fun q : W =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) W _ B Z _ _ Z _ (𝓡 4) W _ A id q
    let dComp := fun q : P' =>
      @mfderiv ℝ _ Z _ _ Z _ (𝓡 4) P' (ASDGeometry.complementTopology G')
        (ASDGeometry.complementCharts G') Z _ _ Z _ (𝓡 4) P
        (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
    B.atlas = A.atlas →
    (∀ s : Completion.Surface d, Completion.surfaceMap d s ∈ (M.normalCharts s).chart.target) →
    (∀ (q : P') (v : Fin 4 → Z), ASDGeometry.orientationForm G' q v =
      ASDGeometry.orientationForm G q (fun i => dComp q (v i))) →
    ∀ (p : W) (v : Fin 4 → Z),
      @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation p v =
      @SmoothOrientation.topForm 4 W _ A G.ambientOrientation p (fun i => dAmb p (v i)) := by
  intro K d G G' M W A B P P' Z dAmb dComp hAtlas hCover hComp
  let I := 𝓡 4
  obtain ⟨Ω, hΩ⟩ :=
    OriginalASDSameAtlasPreservesItsActualAmbientOrientation.the_same_smooth_atlas_preserves_the_actual_ambient_orientation
      W A B G.ambientManifold G'.ambientManifold hAtlas G.ambientOrientation
  obtain ⟨_, _, hIncl⟩ :=
    OriginalASDTheSameOpenComplementHasItsLiteralIdentityDiffeomorphism.the_same_actual_open_subtype_has_its_literal_identity_diffeomorphism
       W A B G.complementOpen G.ambientManifold G'.ambientManifold hAtlas
  let IA (q : P) :=
    @mfderiv ℝ _ Z _ _ Z _ I P (ASDGeometry.complementTopology G)
      (ASDGeometry.complementCharts G) Z _ _ Z _ I W _ A (Subtype.val : P → W) q
  let IB (q : P') :=
    @mfderiv ℝ _ Z _ _ Z _ I P' (ASDGeometry.complementTopology G')
      (ASDGeometry.complementCharts G') Z _ _ Z _ I W _ B (Subtype.val : P' → W) q
  have hOff (q : P') (v : Fin 4 → Z) :
      @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation q.val v =
      @SmoothOrientation.topForm 4 W _ B Ω q.val v := by
    have hInvert : (IB q).IsInvertible := complement_inclusion_has_invertible_derivative G' q
    let w := fun i => (IB q).inverse (v i)
    have hW (i : Fin 4) : IB q (w i) = v i := hInvert.self_apply_inverse (v i)
    have hD (i : Fin 4) : IA q (dComp q (w i)) = dAmb q.val (v i) :=
      (show IA q (dComp q (w i)) = dAmb q.val (IB q (w i)) from DFunLike.congr_fun (hIncl q) (w i)).trans
        (congrArg (fun x : Z => dAmb q.val x) (hW i))
    have h := hComp q w
    change @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation q.val
        (fun i => IB q (w i)) =
      @SmoothOrientation.topForm 4 W _ A G.ambientOrientation q.val
        (fun i => IA q (dComp q (w i))) at h
    rw [funext hW, funext hD] at h
    exact h.trans (hΩ q.val v).symm
  have hDense := actual_surface_complement_dense G M hCover
  intro p v
  let _ := B
  let _ := G'.ambientManifold
  let c := extChartAt I p
  let z := c p
  have hp : p ∈ c.source := mem_extChartAt_source (I := I) p
  have hz : z ∈ c.target := c.map_source hp
  let readNew : Z → ℝ := fun z =>
    @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation (c.symm z) (@chartFrame 4 W _ B p z)
  let readPullback : Z → ℝ := fun z =>
    @SmoothOrientation.topForm 4 W _ B Ω (c.symm z) (@chartFrame 4 W _ B p z)
  have hContNew : ContinuousOn readNew c.target :=
    (@SmoothOrientation.coefficients_smooth 4 W _ B G'.ambientOrientation p).continuousOn
  have hContPullback : ContinuousOn readPullback c.target :=
    (@SmoothOrientation.coefficients_smooth 4 W _ B Ω p).continuousOn
  let V := c.target ∩ c.symm ⁻¹' (range (Completion.surfaceMap d))ᶜ
  have hClosure : c.target ⊆ closure V :=
    target_subset_closure_of_dense_inverse c (isOpen_extChartAt_source (I := I) p)
      (continuousOn_extChartAt (I := I) p) hDense
  have hEq : Set.EqOn readNew readPullback V :=
    fun x hx => hOff ⟨c.symm x, hx.2⟩ (@chartFrame 4 W _ B p x)
  have hAt : readNew z = readPullback z :=
    (hEq.of_subset_closure hContNew hContPullback Set.inter_subset_left hClosure) hz
  have hInv := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hz
  have hRange : range I = (univ : Set Z) := by simp [I]
  rw [hRange, mfderivWithin_univ] at hInv
  obtain ⟨L, hL⟩ := hInv
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.trans L
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
  have hFrame (i : Fin 4) : b i = @chartFrame 4 W _ B p z i := by
    change L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm
      (EuclideanSpace.basisFun (Fin 4) ℝ i)) = _
    exact DFunLike.congr_fun hL _
  let F := @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation p
  let H := @SmoothOrientation.topForm 4 W _ B Ω p
  have hFrameValue : F (@chartFrame 4 W _ B p z) = H (@chartFrame 4 W _ B p z) := by
    change @SmoothOrientation.topForm 4 W _ B G'.ambientOrientation (c.symm z) (@chartFrame 4 W _ B p z) =
      @SmoothOrientation.topForm 4 W _ B Ω (c.symm z) (@chartFrame 4 W _ B p z) at hAt
    rw [show c.symm z = p from c.left_inv hp] at hAt
    exact hAt
  have hBasis : F b = H b := by
    rw [show (b : Fin 4 → Z) = @chartFrame 4 W _ B p z from funext hFrame]
    exact hFrameValue
  calc
    _ = F b * b.det v := DFunLike.congr_fun (F.toAlternatingMap.eq_smul_basis_det b) v
    _ = H b * b.det v := by rw [hBasis]
    _ = H v := (DFunLike.congr_fun (H.toAlternatingMap.eq_smul_basis_det b) v).symm
    _ = _ := hΩ p v

#print axioms the_same_complement_orientation_fixes_the_actual_ambient_orientation

end KnotHolonomy.ProofExecution20261113.OriginalASDComplementOrientationFixesItsActualAmbientOrientation
