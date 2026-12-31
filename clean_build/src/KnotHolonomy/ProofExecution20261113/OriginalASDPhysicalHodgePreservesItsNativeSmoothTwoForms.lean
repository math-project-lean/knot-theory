import KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.FullContracts20261013.ASDSectors Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise Manifold
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

universe u


set_option maxHeartbeats 1100000
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Bundle

private abbrev AdModel := ASDAdjoint.AdjointModel

section OpenImmersionCoordinates
variable {P Q H K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ P H} {J : ModelWithCorners ℝ Q K}
  [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]

set_option linter.style.haveILetI false in
/-- The actual inverse germ of an open immersion is smooth at the image point. -/
private theorem smooth_open_immersion_inverse
    (f : M → N) (hOpen : Topology.IsOpenEmbedding f) (p : M)
    (hImm : IsImmersionAt I J ∞ f p) :
    ∃ j : N → M, ContMDiffAt J I ∞ j (f p) ∧
      (∀ᶠ x in 𝓝 p, j (f x) = x) ∧ (∀ᶠ y in 𝓝 (f p), f (j y) = y) ∧
      (∀ᶠ y in 𝓝 (f p), ContMDiffAt J I ∞ j y) := by
  obtain ⟨F, hF, hSpace, hf⟩ := hImm
  letI := hF
  letI := hSpace
  let e := hf.domChart.extend I
  let c := hf.codChart.extend J
  let j : N → M := fun y => e.symm ((hf.equiv.symm (c y)).1)
  have heq (x : M) (hx : x ∈ hf.domChart.source) :
      c (f x) = hf.equiv (e x, 0) := by
    have hx' : x ∈ e.source := by simpa only [e, OpenPartialHomeomorph.extend_source] using hx
    have h := hf.writtenInCharts (e.map_source hx')
    change c (f (e.symm (e x))) = hf.equiv (e x, 0) at h
    rwa [e.left_inv hx'] at h
  have hj (x : M) (hx : x ∈ hf.domChart.source) : j (f x) = x := by
    have hx' : x ∈ e.source := by simpa only [e, OpenPartialHomeomorph.extend_source] using hx
    change e.symm ((hf.equiv.symm (c (f x))).1) = x
    rw [heq x hx, hf.equiv.symm_apply_apply, e.left_inv hx']
  have hLocal (x : M) (hx : x ∈ hf.domChart.source) (hx' : f x ∈ hf.codChart.source) :
      ContMDiffAt J I ∞ j (f x) := by
    have hc := hf.codChart.contMDiffAt_extend hf.codChart_mem_maximalAtlas hx'
    have he : e x ∈ e.target := e.map_source (by simpa only [e, OpenPartialHomeomorph.extend_source] using hx)
    have hopen : IsOpen e.target := hf.domChart.isOpen_extend_target
    have hESmooth : ContMDiffOn 𝓘(ℝ, P) I ∞ e.symm e.target :=
      by simpa only [e, OpenPartialHomeomorph.extend_target'] using
        (contMDiffOn_extend_symm hf.domChart_mem_maximalAtlas)
    have hEs := (hESmooth (e x) he).contMDiffAt (hopen.mem_nhds he)
    have hReduce : (hf.equiv.symm (c (f x))).1 = e x := by rw [heq x hx, hf.equiv.symm_apply_apply]
    let L : Q →L[ℝ] P := (ContinuousLinearMap.fst ℝ P F).comp hf.equiv.symm.toContinuousLinearMap
    have hc' : ContMDiffAt J 𝓘(ℝ, P) ∞ (L ∘ c) (f x) :=
      L.contDiff.contMDiff.contMDiffAt.comp _ hc
    exact hEs.comp_of_eq hc' hReduce
  have hU : IsOpen (f '' hf.domChart.source) := hOpen.isOpenMap _ hf.domChart.open_source
  have hNear : ∀ᶠ y in 𝓝 (f p), y ∈ f '' hf.domChart.source :=
    hU.mem_nhds (mem_image_of_mem f hf.mem_domChart_source)
  refine ⟨j, hLocal p hf.mem_domChart_source hf.mem_codChart_source, ?_, ?_, ?_⟩
  · exact Filter.mem_of_superset (hf.domChart.open_source.mem_nhds hf.mem_domChart_source) hj
  · filter_upwards [hNear] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    rw [hj x hx]
  · filter_upwards [hNear, hf.codChart.open_source.mem_nhds hf.mem_codChart_source] with y hy hc'
    obtain ⟨x,hx,rfl⟩ := hy
    exact hLocal x hx hc'


private theorem open_immersion_has_invertible_differential
    (f : M → N) (hOpen : Topology.IsOpenEmbedding f) (p : M)
    (hImm : IsImmersionAt I J ∞ f p) :
    (mfderiv I J f p).IsInvertible := by
  obtain ⟨j, hj, hL, hR, _⟩ := smooth_open_immersion_inverse f hOpen p hImm
  have hqp : j (f p) = p := hL.self_of_nhds
  have hf := hImm.contMDiffAt.mdifferentiableAt (by simp)
  have hJ := hj.mdifferentiableAt (by simp)
  let d := mfderiv I J f p
  let di := mfderiv J I j (f p)
  have hL' : (j ∘ f) =ᶠ[𝓝 p] id := hL
  have hR' : (f ∘ j) =ᶠ[𝓝 (f p)] id := hR
  have hLeft : di.comp d = ContinuousLinearMap.id ℝ _ := by
    have h := mfderiv_comp p hJ hf
    rw [hL'.mfderiv_eq, mfderiv_id] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h v
    exact hv.symm
  have hRight : d.comp di = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    have h := mfderiv_comp_apply_of_eq (x := f p) (y := p) hf hJ hqp v
    rw [hR'.mfderiv_eq, mfderiv_id] at h
    change v = (d.comp di) v at h
    exact h.symm
  exact ContinuousLinearMap.IsInvertible.of_inverse hRight hLeft



end OpenImmersionCoordinates

section ActualCoverDeck
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  {ν : ℕ} {omega : ℝ}

private theorem actual_normal_projection_coordinates (z : Model 4) :
    ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;> simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left]

private theorem actual_normal_cover_coordinates (n : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z) =
      NormalCone.coverMap n (ASDGeometry.normalProjection z) := by
  let a := NormalCone.coverMap n (ASDGeometry.normalProjection z)
  change ASDGeometry.normalProjection
        (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion a) = a
  rw [actual_normal_projection_coordinates]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion, EuclideanSpace.inner_single_left]

private theorem actual_off_axis_source_iff (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4) :
    z ∈ ASDAdjoint.OffAxisSource (G := G) ν C ↔
      z ∈ ASDGeometry.uniformizingSource G ν C ∧ ASDGeometry.normalProjection z ≠ 0 := by
  constructor
  · rintro ⟨hz, hno⟩
    refine ⟨hz, ?_⟩
    intro h
    apply hno
    apply (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).2
    have hzero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
      norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
    unfold ASDGeometry.normalUniformizingCoordinates
    rw [h, hzero, map_zero, add_zero]
    constructor <;> simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left]
  · rintro ⟨hz,hN⟩
    refine ⟨hz,?_⟩
    intro h
    have hZ := (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).1 h
    apply NormalCone.coverMap_ne_zero ν hN
    rw [← actual_normal_cover_coordinates, actual_normal_projection_coordinates]
    ext i
    fin_cases i <;> simp [hZ.1,hZ.2]

private theorem actual_off_axis_source_dense_in_uniformizing_source
    (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.uniformizingSource G ν C ⊆ closure (ASDAdjoint.OffAxisSource (G := G) ν C) := by
  let N := ASDGeometry.normalProjection.toLinearMap.ker
  have hN : N ≠ ⊤ := by
    intro h
    have hL : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) ∈ N := by
      rw [h]
      exact Submodule.mem_top
    have h := LinearMap.mem_ker.mp hL
    change ASDGeometry.normalProjection (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 at h
    rw [actual_normal_projection_coordinates] at h
    have h₀ := congrFun (congrArg WithLp.ofLp h) (0 : Fin 2)
    simp at h₀
  have hDense : Dense (N : Set (Model 4))ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra hn
    exact hN (N.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr hn))
  have hEq : ASDAdjoint.OffAxisSource (G := G) ν C =
      ASDGeometry.uniformizingSource G ν C ∩ (N : Set (Model 4))ᶜ := by
    ext z
    rw [actual_off_axis_source_iff]
    rfl
  intro z hz
  rw [hEq]
  exact hDense.open_subset_closure_inter (ASDGeometry.uniformizingSource_isOpen G ν C) hz

set_option linter.style.haveILetI false in
private theorem actual_deck_coordinate_tangent
    (E : FramedSU2Bundle.{u} d G) (C : ASDAdjoint.OrbifoldChart E ν omega)
    (k : ℤ) (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let p := ASDAdjoint.coverPoint ν C.chart
    ∃ (y : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : p y = p z),
      y.val = ASDAdjoint.deckCoordinates ν k z.val ∧
      ∀ v : Model 4, (ASDAdjoint.coverTangent ν C.chart y
        (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val v) : Model 4) =
          (ASDAdjoint.coverTangent ν C.chart z v : Model 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let r := ASDAdjoint.deckCoordinates ν k
  let f := ASDGeometry.uniformizingMap G ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let p := ASDAdjoint.coverPoint ν C.chart
  let I := 𝓘(ℝ, Model 4)
  have hU := C.uniformizing_open.mem_nhds z.property.1
  have hBase : f ∘ r =ᶠ[𝓝 z.val] f := by
    filter_upwards [hU] with x hx
    exact C.deck_base k x hx
  have hrz : r z.val ∈ O :=
    ⟨C.deck_source k z.val z.property.1, (C.deck_base k z.val z.property.1).symm ▸ z.property.2⟩
  let y : O := ⟨r z.val,hrz⟩
  have hp : p y = p z := Subtype.ext (C.deck_base k z.val z.property.1)
  have hr : ContDiff ℝ ∞ r := ASDGeometry.tangentialProjection.contDiff.add
    (ASDGeometry.normalInclusion.contDiff.comp
      ((CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν k)).contDiff.comp ASDGeometry.normalProjection.contDiff))
  refine ⟨y,hp,rfl,?_⟩
  intro v
  have hFy := (ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart y.property.1
    ((actual_off_axis_source_iff C.chart y.val).mp y.property).2).mdifferentiableAt (by simp)
  have hDer := mfderiv_comp_apply z.val hFy (hr.contMDiff.mdifferentiableAt (by simp)) v
  rw [hBase.mfderiv_eq] at hDer
  change ASDGeometry.uniformizingDerivative G ν C.chart z.val v =
    ASDGeometry.uniformizingDerivative G ν C.chart y.val (mfderiv I I r z.val v) at hDer
  rw [mfderiv_eq_fderiv] at hDer
  have hDer' : (ASDGeometry.uniformizingDerivative G ν C.chart z.val v : Model 4) =
      (ASDGeometry.uniformizingDerivative G ν C.chart y.val (fderiv ℝ r z.val v) : Model 4) := hDer
  unfold ASDAdjoint.coverTangent
  have hInv (x x' : ASDGeometry.Complement G) (h : x = x') (w : Model 4) :
      (ASDGeometry.inclusionDerivativeInverse G x w : Model 4) =
        (ASDGeometry.inclusionDerivativeInverse G x' w : Model 4) := by
    cases h
    rfl
  change (ASDGeometry.inclusionDerivativeInverse G (p y)
      (ASDGeometry.uniformizingDerivative G ν C.chart y.val (fderiv ℝ r z.val v)) : Model 4) =
    (ASDGeometry.inclusionDerivativeInverse G (p z)
      (ASDGeometry.uniformizingDerivative G ν C.chart z.val v) : Model 4)
  rw [← hDer']
  exact hInv _ _ hp _

end ActualCoverDeck

section DeckFromActualValues
open KnotHolonomy.Dots.Development.SingularAnalysis

set_option linter.style.haveILetI false in
private theorem smooth_native_cover_read_is_actual_deck_equivariant
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (C : ASDAdjoint.OrbifoldChart E ν omega)
    (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
    (f : Model 4 → (Model 4 [×p]→L[ℝ] AdModel))
    (hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ (z : ASDAdjoint.OffAxisSource ν C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ASDAdjoint.OrbifoldSmoothTensorInChart E C p T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro read
  refine ⟨f,hf,read,?_⟩
  intro k z hz v
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let r := ASDAdjoint.deckCoordinates ν k
  let R : Model 4 →L[ℝ] Model 4 := ASDGeometry.tangentialProjection +
    ASDGeometry.normalInclusion.comp
      ((CompatibleCover.normalRotation (ASDAdjoint.deckCircle ν k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ASDGeometry.normalProjection)
  have hR : r = R := rfl
  have hd (x : Model 4) : fderiv ℝ r x = R := by rw [hR,R.fderiv]
  change f (r z) (fun i => fderiv ℝ r z (v i)) = C.isotropy k (f z v)
  rw [hd]
  let left (x : Model 4) := f (r x) (fun i => R (v i))
  let right (x : Model 4) := C.isotropy k (f x v)
  have hL : ContinuousOn left U :=
    (ContinuousMultilinearMap.apply ℝ _ _ _).continuous.comp_continuousOn
      (hf.continuousOn.comp R.continuous.continuousOn (fun x hx => C.deck_source k x hx))
  have hRhs : ContinuousOn right U :=
    (C.isotropy k).continuous.comp_continuousOn
      ((ContinuousMultilinearMap.apply ℝ _ _ _).continuous.comp_continuousOn hf.continuousOn)
  have hEq : EqOn left right O := by
    intro x hx
    let a : O := ⟨x,hx⟩
    obtain ⟨b,hp,hb,htan⟩ := actual_deck_coordinate_tangent E C k a
    change f (ASDAdjoint.deckCoordinates ν k a.val) (fun i => R (v i)) = C.isotropy k (f a.val v)
    rw [← hb,read b,read a]
    have ht (i : Fin p) : (ASDAdjoint.coverTangent ν C.chart b (R (v i)) : Model 4) =
        (ASDAdjoint.coverTangent ν C.chart a (v i) : Model 4) := by
      have h₁ := htan (v i)
      change (ASDAdjoint.coverTangent ν C.chart b (fderiv ℝ r a.val (v i)) : Model 4) =
        (ASDAdjoint.coverTangent ν C.chart a (v i) : Model 4) at h₁
      rwa [hd] at h₁
    have hTransport (q q' : ASDGeometry.Complement G) (h : q = q') (w : Fin p → Model 4) :
        T q' w = h ▸ T q w := by
      cases h
      rfl
    have hNat : T (ASDAdjoint.coverPoint ν C.chart b)
        (fun i => ASDAdjoint.coverTangent ν C.chart b (R (v i))) =
      hp.symm ▸ T (ASDAdjoint.coverPoint ν C.chart a)
        (fun i => ASDAdjoint.coverTangent ν C.chart a (v i)) := by
      rw [← hTransport _ _ hp.symm]
      congr 1
      exact funext ht
    rw [hNat]
    exact C.deck_fibers k a b hb hp _
  exact hEq.of_subset_closure hL hRhs (fun _ hx => hx.1)
    (actual_off_axis_source_dense_in_uniformizing_source C.chart) hz

end DeckFromActualValues

section NormalCoverOrientation
open Module KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open scoped Matrix

private theorem normal_cover_det (n : ℕ) {z : Model 2} (hz : z ≠ 0) :
    ((fderiv ℝ (coverMap n) z).toLinearMap).det = (n : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let p : ℝ × ℝ := (‖z‖, (normalComplexCLM z).arg)
  have hp : 0 < p.1 := norm_pos_iff.mpr hz
  have hP : polarPoint p = z := polarPoint_norm_arg z
  let e₀ : ℝ × ℝ := (1,0)
  let e₁ : ℝ × ℝ := (0,1)
  let r (θ : ℝ) := circlePoint (Circle.exp θ)
  have hDet (θ m : ℝ) :
      b.det ![r θ, m • quarterTurn (r θ)] = m := by
    rw [b.det_apply,Matrix.det_fin_two]
    have a : (r θ) 0 * (r θ) 0 + (r θ) 1 * (r θ) 1 = 1 := by
      rw [← inner_coordinates, real_inner_self_eq_norm_sq]
      simp [r]
    change (r θ) 0 * (m * (r θ) 0) - (m * (-(r θ) 1)) * (r θ) 1 = m
    linear_combination m * a
  have h₀ : polarDerivative p e₀ = r p.2 := by simp [polarDerivative_apply,e₀,r]
  have h₁ : polarDerivative p e₁ = p.1 • quarterTurn (r p.2) := by simp [polarDerivative_apply,e₁,r]
  let L := fderiv ℝ (coverMap n) z
  have hL₀ : L (r p.2) = r ((n : ℝ) * p.2) := by
    rw [← h₀]
    change fderiv ℝ (coverMap n) z (polarDerivative p e₀) = _
    rw [← hP]
    rw [coverMap_fderiv_polar n hp,(coveredPolar_hasFDerivAt (n : ℝ) p).fderiv]
    simp [ContinuousLinearMap.comp_apply,polarDerivative_apply,angleCover_apply,e₀,r]
  have hL₁ :
      L (p.1 • quarterTurn (r p.2)) = (p.1 * (n : ℝ)) • quarterTurn (r ((n : ℝ) * p.2)) := by
    rw [← h₁]
    change fderiv ℝ (coverMap n) z (polarDerivative p e₁) = _
    rw [← hP]
    rw [coverMap_fderiv_polar n hp,(coveredPolar_hasFDerivAt (n : ℝ) p).fderiv]
    simp [ContinuousLinearMap.comp_apply,polarDerivative_apply,angleCover_apply,e₁,r]
  have h := b.det_comp L.toLinearMap ![r p.2,p.1 • quarterTurn (r p.2)]
  have hV : L.toLinearMap ∘ ![r p.2,p.1 • quarterTurn (r p.2)] =
      ![r ((n : ℝ) * p.2),(p.1 * (n : ℝ)) • quarterTurn (r ((n : ℝ) * p.2))] := by
    funext i
    fin_cases i
    · exact hL₀
    · exact hL₁
  rw [hV,hDet,hDet] at h
  exact (mul_right_cancel₀ hp.ne') (h.symm.trans (mul_comm _ _))

end NormalCoverOrientation

section FourDimensionalHodge

open scoped Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Vec4 := Fin 4 → ℝ

private def wedgeCoeff (x y : Vec4) (i : Fin 6) : ℝ :=
  x (ASDGeometry.pairFirst i) * y (ASDGeometry.pairSecond i) -
    x (ASDGeometry.pairSecond i) * y (ASDGeometry.pairFirst i)

private def rowsDet (x y z w : Vec4) : ℝ :=
  (Matrix.of (![x, y, z, w] : Fin 4 → Fin 4 → ℝ)).det

private theorem rowsDet_wedges (x y z w : Vec4) :
    rowsDet x y z w = ∑ i : Fin 6,
      wedgeCoeff x y i * wedgeCoeff z w (ASDGeometry.complementaryPair i) := by
  unfold rowsDet
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ, wedgeCoeff,
    ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair]
  norm_num [Fin.succAbove, Matrix.of_apply]
  ring

private theorem rowsDet_mulVec (Q : Mat4) (x y z w : Vec4) :
    rowsDet (Q *ᵥ x) (Q *ᵥ y) (Q *ᵥ z) (Q *ᵥ w) = rowsDet x y z w * Q.det := by
  let A : Mat4 := Matrix.of ![x, y, z, w]
  have he : Matrix.of ![Q *ᵥ x, Q *ᵥ y, Q *ᵥ z, Q *ᵥ w] = A * Qᵀ := by
    ext i j
    fin_cases i <;> simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  unfold rowsDet
  rw [he, Matrix.det_mul, Matrix.det_transpose]

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

private def raisedRow (R : Mat4) (T : Fin 4 → Fin 4 → A) (i j : Fin 4) : A :=
  ∑ k : Fin 4, ∑ l : Fin 4, (R i k * R j l) • T k l

private theorem raisedRow_swap (R : Mat4) (T : Fin 4 → Fin 4 → A)
    (hT : ∀ k l, T l k = -T k l) (i j : Fin 4) :
    raisedRow R T j i = -raisedRow R T i j := by
  unfold raisedRow
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← smul_neg]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hT, mul_comm (R j l) (R i k)]

private def coordinateHodge (R : Mat4) (T : Fin 4 → Fin 4 → A) (x y : Vec4) : A :=
  ∑ i : Fin 6, wedgeCoeff x y i •
    raisedRow R T (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))

private theorem determinant_contracts_two_indices (R : Mat4) (T : Fin 4 → Fin 4 → A)
    (hT : ∀ k l, T l k = -T k l) (x y : Vec4) :
    (∑ k : Fin 4, ∑ l : Fin 4, rowsDet x y (fun i => R i k) (fun i => R i l) • T k l) =
      (2 : ℝ) • coordinateHodge R T x y := by
  have hrow (i j : Fin 4) :
      (∑ k : Fin 4, ∑ l : Fin 4, (R i k * R j l - R j k * R i l) • T k l) =
        (2 : ℝ) • raisedRow R T i j := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    change raisedRow R T i j - raisedRow R T j i = _
    rw [raisedRow_swap R T hT i j, sub_neg_eq_add, two_smul]
  let f (k l : Fin 4) (i : Fin 6) :=
    wedgeCoeff x y i • (wedgeCoeff (fun j => R j k) (fun j => R j l)
      (ASDGeometry.complementaryPair i) • T k l)
  calc
    _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 6, f k l i := by
      simp only [rowsDet_wedges, Finset.sum_smul, mul_smul, f]
    _ = ∑ k : Fin 4, ∑ i : Fin 6, ∑ l : Fin 4, f k l i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin 6, ∑ k : Fin 4, ∑ l : Fin 4, f k l i := Finset.sum_comm
    _ = _ := by
      simp only [coordinateHodge, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, ← Finset.smul_sum]
      have he := hrow (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))
      change wedgeCoeff x y i • (∑ k : Fin 4, ∑ l : Fin 4,
        (R (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) k *
          R (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) l -
        R (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) k *
          R (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) l) • T k l) = _
      rw [he, smul_comm]

private theorem coordinateHodge_change (Q : Mat4) (T : Fin 4 → Fin 4 → A)
    (hT : ∀ k l, T l k = -T k l) (x y : Vec4) :
    coordinateHodge (Q * Qᵀ) T (Q *ᵥ x) (Q *ᵥ y) =
      Q.det • coordinateHodge Qᵀ T x y := by
  have hcol (k : Fin 4) :
      (fun i => (Q * Qᵀ) i k) = Q *ᵥ (fun i => Qᵀ i k) := by
    funext i
    rfl
  have h := determinant_contracts_two_indices (Q * Qᵀ) T hT (Q *ᵥ x) (Q *ᵥ y)
  simp only [hcol, rowsDet_mulVec, mul_comm _ Q.det, mul_smul, ← Finset.smul_sum] at h
  rw [determinant_contracts_two_indices Qᵀ T hT, smul_comm Q.det (2 : ℝ)] at h
  have he := congrArg (fun z : A => (2 : ℝ)⁻¹ • z) h
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, one_mul] using he.symm

private theorem inverse_sqrt_gram (G : Mat4) (hG : G.PosDef) :
    let S := CFC.sqrt G;
    let Q := S⁻¹;
    G⁻¹ = Q * Qᵀ ∧ Real.sqrt G.det * Q.det = 1 := by
  intro S Q
  have hS₀ := CFC.sqrt_nonneg G
  have hS₂ : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).2 hG.isUnit
  have hDetUnit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSunit
  have hST : Sᵀ = S := by
    have h := (Matrix.nonneg_iff_posSemidef.mp hS₀).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_nonsing_inv, hST]
  have hSQ : S * Q = 1 := Matrix.mul_nonsing_inv S hDetUnit
  have hdet : 0 ≤ S.det := (Matrix.nonneg_iff_posSemidef.mp hS₀).det_nonneg
  constructor
  · apply Matrix.inv_eq_right_inv
    rw [← hS₂, hQT]
    calc
      (S * S) * (Q * Q) = S * ((S * Q) * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hSQ, Matrix.one_mul]
  · rw [← hS₂, Matrix.det_mul, ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hdet, mul_comm]
    exact Matrix.det_nonsing_inv_mul_det S hDetUnit

private def unitVec (i : Fin 4) : Vec4 := fun j => if j = i then 1 else 0

private theorem mulVec_unitVec (Q : Mat4) (i : Fin 4) :
    Q *ᵥ unitVec i = fun j => Q j i := by
  funext j
  simp [Matrix.mulVec, dotProduct, unitVec, mul_ite]

private theorem wedge_value {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (l r : X →L[ℝ] ℝ) (x y : X) :
    realCovectorWedge l r ![x,y] = l x * r y - l y * r x := by
  change Complex.orthonormalBasisOneI.toBasis.det (fun a : Fin 2 =>
    (l (![x,y] a) : ℂ) + Complex.I * (r (![x,y] a) : ℝ)) = _
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]

private theorem alternating_swap {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace A] (T : X [⋀^Fin 2]→L[ℝ] A) (x y : X) :
    T ![y,x] = -T ![x,y] := by
  have h : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ T.toAlternatingMap.map_swap ![x,y] (by decide : (0 : Fin 2) ≠ 1)

private theorem bilinear_slots {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace A] (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A)
    (v : Fin 4 → X) (x y : Vec4) :
    T ![∑ i, x i • v i, ∑ j, y j • v j] =
      ∑ i : Fin 4, ∑ j : Fin 4, (x i * y j) • T ![v i,v j] := by
  let L (w : X) : X →L[ℝ] A := T.toContinuousLinearMap ![0,w] 0
  let R (w : X) : X →L[ℝ] A := T.toContinuousLinearMap ![w,0] 1
  have hL (s t : X) : L t s = T ![s,t] := by
    change T (Function.update ![0,t] 0 s) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have hR (s t : X) : R s t = T ![s,t] := by
    change T (Function.update ![s,0] 1 t) = _
    congr 1
    funext i
    fin_cases i <;> simp
  rw [← hL, map_sum]
  simp only [hL]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hR, map_sum]
  have hss (w : X) : T ![x i • v i,w] = x i • T ![v i,w] := by
    rw [← hL, map_smul, hL]
  have hsr (j : Fin 4) : T ![v i,y j • v j] = y j • T ![v i,v j] := by
    rw [← hR, map_smul, hR]
  simp only [hR, hss, hsr, smul_smul]

end FourDimensionalHodge

section ReferenceHodgeFrame
open scoped Matrix MatrixOrder
open private pairSign raisedWeight alternating_pair_expansion distribute_raised_coefficients from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

private abbrev V4 := Model 4
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev R4 := Fin 4 → ℝ

private def axis (i : Fin 4) : V4 := EuclideanSpace.single i 1

private theorem coordinate_sum (v : V4) : (∑ i, v.ofLp i • axis i) = v := by
  simpa [axis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

set_option linter.style.haveILetI false in
set_option maxHeartbeats 12000000 in
/-- Matrix expression of a change of basis for the same native Hodge star.
The sign is the actual signed volume of the preferred frame multiplied by
the determinant of the oriented chart frame. -/
private theorem hodge_in_physical_axes
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : V4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F),
      let v := fun i : Fin 4 => e (axis i)
      let M : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
      let A : M4 := fun i j => g.tensor q (v i) (v j)
      Matrix.PosDef A →
      ∀ sgn : ℝ, ASDGeometry.volumeCoefficient G g q * M.det = sgn * Real.sqrt A.det →
      ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g q T ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)] =
          sgn • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k •
            T ![v (ASDGeometry.pairFirst k),v (ASDGeometry.pairSecond k)] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ e T v M A hApos sgn hOrientation l
  classical
  let f := ASDGeometry.tangentFrame G q
  let c := ASDGeometry.tangentCoordinates G q
  let G₀ := ASDGeometry.metricGram G g q
  let readN := fun i j : Fin 4 => T ![f i,f j]
  let readA := fun i j : Fin 4 => T ![v i,v j]
  let eval := fun (w : R4) => c.symm (WithLp.toLp 2 w)
  have hExpand (w : R4) : eval w = ∑ i, w i • f i := by
    symm
    simpa only [f, ASDGeometry.tangentFrame, map_sum, map_smul,
      EuclideanSpace.basisFun_apply,axis,eval,c] using
      congrArg c.symm (coordinate_sum (WithLp.toLp 2 w : V4))
  have hMat (w : R4) : M *ᵥ w = (c (e (WithLp.toLp 2 w))).ofLp := by
    funext i
    let p : V4 →L[ℝ] ℝ := PiLp.proj 2 _ i
    let D := p.comp (c.toContinuousLinearMap.comp e.toContinuousLinearMap)
    change (∑ j, M i j * w j) = D (WithLp.toLp 2 w)
    rw [← coordinate_sum (WithLp.toLp 2 w : V4), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change M i j * w j = w j * M i j
    exact mul_comm _ _
  have hMe (w : R4) : eval (M *ᵥ w) = ∑ i, w i • v i := by
    rw [hMat]
    change c.symm (WithLp.toLp 2 ((c (e (WithLp.toLp 2 w))).ofLp)) = _
    rw [WithLp.toLp_ofLp, c.symm_apply_apply]
    simpa only [v, map_sum, map_smul] using
      (congrArg e (coordinate_sum (WithLp.toLp 2 w : V4))).symm
  have hUnit (i : Fin 4) : eval (M *ᵥ unitVec i) = v i := by
    rw [hMe]
    simp [unitVec, ite_smul]
  have hMunit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro a b h
    rw [hMat, hMat] at h
    have h' : c (e (WithLp.toLp 2 a)) = c (e (WithLp.toLp 2 b)) := WithLp.ofLp_injective 2 h
    exact WithLp.toLp_injective 2 (e.injective (c.injective h')))
  have hMtInv : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hMunit
  have hGram : A = Mᵀ * (G₀ * M) := by
    ext i j
    change g.tensor q (v i) (v j) = (Mᵀ * (G₀ * M)) i j
    rw [← hUnit i, ← hUnit j, hExpand, hExpand, mulVec_unitVec, mulVec_unitVec]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    change M m j * (M k i * G₀ k m) = M k i * (G₀ k m * M m j)
    ring
  have hInv : G₀⁻¹ = M * (A⁻¹ * Mᵀ) := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = (Mᵀ)⁻¹ * (A * (A⁻¹ * Mᵀ)) := by
        nth_rw 2 [hGram]
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMtInv, Matrix.one_mul]
      _ = 1 := by
        rw [← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hApos.isUnit),
          Matrix.one_mul, Matrix.nonsing_inv_mul _ hMtInv]
  let S := CFC.sqrt A
  let Q := S⁻¹
  let R := M * Q
  obtain ⟨hQ, _⟩ := inverse_sqrt_gram A hApos
  have hR : G₀⁻¹ = R * Rᵀ := by
    change A⁻¹ = Q * Qᵀ at hQ
    rw [hInv, hQ]
    simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    ((CFC.isUnit_sqrt_iff A hApos.posSemidef.nonneg).mpr hApos.isUnit)
  have hQu (i : Fin 4) : Q *ᵥ (S *ᵥ unitVec i) = unitVec i := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
  have hRu (i : Fin 4) : R *ᵥ (S *ᵥ unitVec i) = M *ᵥ unitVec i := by
    change (M * Q) *ᵥ (S *ᵥ unitVec i) = M *ᵥ unitVec i
    rw [← Matrix.mulVec_mulVec, hQu]
  have hRaised (i j : Fin 4) : raisedRow Rᵀ readN i j = raisedRow Qᵀ readA i j := by
    have hCol (k : Fin 4) : (fun m => R m k) = M *ᵥ (fun m => Q m k) := rfl
    calc
      _ = T ![eval (fun m => R m i), eval (fun m => R m j)] := by
        simp only [hExpand]
        exact (bilinear_slots T.toContinuousMultilinearMap f (fun m => R m i) (fun m => R m j)).symm
      _ = _ := by
        simp only [hCol, hMe]
        exact bilinear_slots T.toContinuousMultilinearMap v (fun m => Q m i) (fun m => Q m j)
  have hCov (w : R4) (i : Fin 4) : ASDGeometry.tangentCovector G q i (eval w) = w i := by
    change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) (c (c.symm (WithLp.toLp 2 w))) = _
    rw [c.apply_symm_apply]
    rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  have hRaw (a b : R4) :
      ASDGeometry.hodgeAt G g q T ![eval a,eval b] =
        ASDGeometry.volumeCoefficient G g q • coordinateHodge G₀⁻¹ readN a b := by
    unfold ASDGeometry.hodgeAt coordinateHodge
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      ASDGeometry.twoFormBasis, wedge_value, hCov]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (b (ASDGeometry.pairFirst k)) (a (ASDGeometry.pairSecond k))]
    exact smul_comm (wedgeCoeff a b k) (ASDGeometry.volumeCoefficient G g q)
      (raisedRow G₀⁻¹ readN (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))
  have hChange (i j : Fin 4) :
      ASDGeometry.hodgeAt G g q T ![v i,v j] =
        (sgn * Real.sqrt A.det) • coordinateHodge A⁻¹ readA (unitVec i) (unitVec j) := by
    let a := S *ᵥ unitVec i
    let b := S *ᵥ unitVec j
    have hRi : R *ᵥ a = M *ᵥ unitVec i := hRu i
    have hRj : R *ᵥ b = M *ᵥ unitVec j := hRu j
    have hQi : Q *ᵥ a = unitVec i := hQu i
    have hQj : Q *ᵥ b = unitVec j := hQu j
    have hQ' : A⁻¹ = Q * Qᵀ := hQ
    have hVol : ASDGeometry.volumeCoefficient G g q * R.det = (sgn * Real.sqrt A.det) * Q.det := by
      change ASDGeometry.volumeCoefficient G g q * (M * Q).det = (sgn * Real.sqrt A.det) * Q.det
      rw [Matrix.det_mul, ← mul_assoc, hOrientation]
    rw [← hUnit i, ← hUnit j, ← hRi, ← hRj, hRaw, hR, hQ', ← hQi, ← hQj]
    rw [coordinateHodge_change R readN (fun k m => alternating_swap T (f k) (f m)),
      coordinateHodge_change Q readA (fun k m => alternating_swap T (v k) (v m))]
    rw [smul_smul, smul_smul, hVol]
    simp only [coordinateHodge, hRaised]
  have hPick (k : Fin 6) :
      wedgeCoeff (unitVec (ASDGeometry.pairFirst l)) (unitVec (ASDGeometry.pairSecond l)) k =
        if k = l then (1 : ℝ) else 0 := by
    fin_cases l <;> fin_cases k <;>
      norm_num [wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond]
  rw [hChange, coordinateHodge]
  simp only [hPick, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← smul_smul]
  congr 1
  change Real.sqrt A.det • (∑ i : Fin 4, ∑ j : Fin 4, raisedWeight A l i j • readA i j) = _
  let picked (j : Fin 6) := T ![v (ASDGeometry.pairFirst j),v (ASDGeometry.pairSecond j)]
  calc
    _ = Real.sqrt A.det • (∑ i : Fin 4, ∑ j : Fin 4, raisedWeight A l i j •
        (∑ k : Fin 6, pairSign i j k • picked k)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z : F => raisedWeight A l i j • z)
        (alternating_pair_expansion T v i j)
    _ = _ := distribute_raised_coefficients (Real.sqrt A.det) (raisedWeight A l) picked


end ReferenceHodgeFrame

section OrientationVolumeMatch
open Module
open scoped Matrix MatrixOrder

private theorem evaluated_top_form_basis_det {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (b : Basis (Fin n) ℝ V)
    (f : V [⋀^Fin n]→L[ℝ] ℝ) (w : Fin n → V) :
    f w = f b * b.det w := by
  exact congrArg (fun a : V [⋀^Fin n]→ₗ[ℝ] ℝ => a w) (f.toAlternatingMap.eq_smul_basis_det b)

set_option linter.style.haveILetI false in
private theorem physical_volume_coefficient_in_actual_axes
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q),
      let v := fun j : Fin 4 => e (axis j)
      let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
      let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
      Matrix.PosDef A →
      ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) ≠ 0 →
      ASDGeometry.volumeCoefficient G g q * M.det =
        (if 0 < ASDGeometry.orientationForm G q v then (1 : ℝ) else -1) * Real.sqrt A.det := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e v M A hA hne
  let c := ASDGeometry.tangentCoordinates G q
  let w := ASDGeometry.tangentFrame G q
  let H := ASDGeometry.metricGram G g q
  let O := ASDGeometry.orientationForm G q
  let basis := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let B := basis.map c.symm.toLinearEquiv
  have hB : (B : Fin 4 → TangentSpace (𝓡 4) q) = w := by
    funext i
    simp only [B, Basis.coe_map, Function.comp_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      basis, OrthonormalBasis.coe_toBasis, w, ASDGeometry.tangentFrame, c]
  have hDet : B.det v = M.det := by
    rw [Basis.det_apply]
    congr 1
  have hO : O v = O w * M.det := by
    rw [evaluated_top_form_basis_det B O v, hB,hDet]
  have hCoord (i : Fin 4) : v i = ∑ k, M k i • w k := by
    apply c.injective
    simp only [map_sum,map_smul,w,ASDGeometry.tangentFrame,c,ContinuousLinearEquiv.apply_symm_apply]
    simpa [M,c,axis,EuclideanSpace.basisFun_apply] using (coordinate_sum (c (v i))).symm
  have hGram : A = Mᵀ * (H * M) := by
    ext i j
    change g.tensor q (v i) (v j) = (Mᵀ * (H * M)) i j
    rw [hCoord i,hCoord j]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.transpose_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    change M l j * (M k i * H k l) = M k i * (H k l * M l j)
    ring
  have hDetA : A.det = M.det ^ 2 * H.det := by
    rw [hGram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  have hDetM : M.det ≠ 0 := by
    intro h
    have ha := hA.det_pos
    rw [hDetA,h] at ha
    norm_num at ha
  have hSqrt : Real.sqrt A.det = |M.det| * Real.sqrt H.det := by
    rw [hDetA, Real.sqrt_mul (sq_nonneg M.det), Real.sqrt_sq_eq_abs]
  change (if 0 < O w then (1 : ℝ) else -1) * Real.sqrt H.det * M.det =
    (if 0 < O v then (1 : ℝ) else -1) * Real.sqrt A.det
  rw [hO,hSqrt]
  rcases lt_or_gt_of_ne hDetM with hm|hm <;> rcases lt_or_gt_of_ne hne with ho|ho
  · rw [ite_eq_right (not_lt_of_ge ho.le),ite_eq_left (mul_pos_of_neg_of_neg ho hm),abs_of_neg hm]
    ring
  · rw [ite_eq_left ho,ite_eq_right (not_lt_of_ge (mul_neg_of_pos_of_neg ho hm).le),abs_of_neg hm]
    ring
  · rw [ite_eq_right (not_lt_of_ge ho.le),ite_eq_right (not_lt_of_ge (mul_neg_of_neg_of_pos ho hm).le),abs_of_pos hm]
    ring
  · rw [ite_eq_left ho,ite_eq_left (mul_pos ho hm),abs_of_pos hm]
    ring

end OrientationVolumeMatch

section OrientationSmooth
open Module
private def chartFrameAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (a y : M) (hy : y ∈ (extChartAt (𝓡 n) a).source) :
    Fin n → TangentSpace (𝓡 n) y :=
  fun i => Eq.mp (congrArg (TangentSpace (𝓡 n)) ((extChartAt (𝓡 n) a).left_inv hy))
    (chartFrame a ((extChartAt (𝓡 n) a) y) i)

private theorem orientation_chartFrameAt_eq {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) :
    O.topForm y (chartFrameAt a y hy) =
      O.topForm ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) y))
        (chartFrame a ((extChartAt (𝓡 n) a) y)) := by
  have hg : ∀ (x y : M) (e : x = y) (u : Fin n → TangentSpace (𝓡 n) x),
      O.topForm y (fun i => Eq.mp (congrArg (TangentSpace (𝓡 n)) e) (u i)) = O.topForm x u := by
    intro x y e u
    cases e
    rfl
  exact hg _ _ ((extChartAt (𝓡 n) a).left_inv hy) _

private theorem chartFrameAt_eq_symmL {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (a y : M) (hy : y ∈ (extChartAt (𝓡 n) a).source) (i : Fin n) :
    chartFrameAt a y hy i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ y
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let c := extChartAt (𝓡 n) a
  let tr : Model n →L[ℝ] Model n := (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).symmL ℝ y
  have hc : tr = (mfderivWithin 𝓘(ℝ, Model n) (𝓡 n) c.symm
      (range (𝓡 n)) (c y) : Model n →L[ℝ] Model n) :=
    TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := a) (x := y) (by simpa using hy)
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at hc
  have hcast (x x' : M) (h : x = x') (v : TangentSpace (𝓡 n) x) :
      @Eq (Model n) (Eq.mp (congrArg (TangentSpace (𝓡 n)) h) v) v := by
    cases h
    rfl
  change @Eq (Model n)
    (Eq.mp (congrArg (TangentSpace (𝓡 n)) (c.left_inv hy)) (chartFrame a (c y) i))
    (tr (EuclideanSpace.basisFun (Fin n) ℝ i))
  exact (hcast (c.symm (c y)) y (c.left_inv hy) (chartFrame a (c y) i)).trans
    (DFunLike.congr_fun hc (EuclideanSpace.basisFun (Fin n) ℝ i)).symm

private theorem orientation_eval_chart_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (O : SmoothOrientation (n := n) M) (a y : M)
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (u : Fin n → TangentSpace (𝓡 n) y) :
    O.topForm y u = O.topForm y (chartFrameAt a y hy) *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
        (fun i => ((trivializationAt (Model n) (TangentSpace (𝓡 n)) a) ⟨y, u i⟩).2) := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hb : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
  let C := e.continuousLinearEquivAt ℝ y hb
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map C.symm.toLinearEquiv
  have hbasis : (b : Fin n → TangentSpace (𝓡 n) y) = chartFrameAt a y hy := by
    funext i
    rw [chartFrameAt_eq_symmL]
    change C.symm (EuclideanSpace.basisFun (Fin n) ℝ i) = e.symmL ℝ y _
    exact congrFun (e.symm_continuousLinearEquivAt_eq hb) _
  have h := evaluated_top_form_basis_det b (O.topForm y) u
  rw [hbasis] at h
  have hd : b.det u = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i => (e ⟨y, u i⟩).2) := by
    dsimp only [b]
    rw [Module.Basis.det_map]
    congr 1
  rw [hd] at h
  exact h

private theorem modelBasisDet_contDiff (n : ℕ) :
    ContDiff ℝ ∞ (fun v : Fin n → Model n =>
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v) := by
  simp only [Basis.det_apply, Matrix.det_apply, Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  fun_prop

private theorem actual_orientation_evaluation_smoothAt {n m : ℕ} {M X : Type*}
    [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace X] [ChartedSpace (Model m) X] [IsManifold (𝓡 m) ∞ X]
    (O : SmoothOrientation (n := n) M) (s : X → M) (x₀ : X)
    (u : ∀ x, Fin n → TangentSpace (𝓡 n) (s x))
    (hs : ContMDiffAt (𝓡 m) (𝓡 n) ∞ s x₀)
    (hu : ∀ i, ContMDiffAt (𝓡 m) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => Bundle.TotalSpace.mk' (Model n) (s x) (u x i)) x₀) :
    ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ) ∞ (fun x => O.topForm (s x) (u x)) x₀ := by
  let a := s x₀
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let c := fun x i => (e ⟨s x, u x i⟩).2
  have hc : ContMDiffAt (𝓡 m) 𝓘(ℝ, Fin n → Model n) ∞ c x₀ := by
    apply contMDiffAt_pi_space.mpr
    intro i
    exact (Bundle.contMDiffAt_totalSpace.mp (hu i)).2
  have hd : ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ) ∞
      (fun x => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (c x)) x₀ :=
    (modelBasisDet_contDiff n).contDiffAt.contMDiffAt.comp x₀ hc
  have ha : a ∈ (extChartAt (𝓡 n) a).source := mem_extChartAt_source a
  have ha' := (extChartAt (𝓡 n) a).map_source ha
  have hcoeff := ((O.coefficients_smooth a).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds ha')).contMDiffAt.comp x₀
      (contMDiffAt_extChartAt.comp x₀ hs)
  have hp := hcoeff.mul hd
  apply hp.congr_of_eventuallyEq
  have hmem : ∀ᶠ x in 𝓝 x₀, s x ∈ (extChartAt (𝓡 n) a).source :=
    hs.continuousAt ((isOpen_extChartAt_source (I := 𝓡 n) a).mem_nhds ha)
  filter_upwards [hmem] with x hx
  have h := orientation_eval_chart_coordinates O a (s x) hx (u x)
  rw [orientation_chartFrameAt_eq] at h
  simpa only [Pi.mul_apply, Function.comp_def, a, c, e] using h

private theorem actual_chart_orientation_coefficient_regular
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (O : SmoothOrientation (n := 4) M) (f : Model 4 → M)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ f U)
    (hI : ∀ x ∈ U,(mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f x).IsInvertible) :
    let ρ (z : Model 4) := O.topForm (f z) (fun i => mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z (axis i))
    ∀ x ∈ U, ρ x ≠ 0 ∧ ContinuousAt ρ x := by
  let I := 𝓘(ℝ,Model 4)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  intro ρ x hx
  have hfx := (hf x hx).contMDiffAt (hU.mem_nhds hx)
  have hNonzero : ρ x ≠ 0 := by
    obtain ⟨ef,hef⟩ := hI x hx
    let c := b.map ef.toLinearEquiv
    have hBasis : O.topForm (f x) c = ρ x := by
      change O.topForm (f x) (fun i => ef (b i)) = _
      have hfield (i : Fin 4) : ef (b i) = mfderiv I (𝓡 4) f x (axis i) := by
        have hBi : b i = axis i := by
          simp only [b, OrthonormalBasis.coe_toBasis, axis, EuclideanSpace.basisFun_apply]
        change ef.toContinuousLinearMap (b i) = _
        rw [DFunLike.congr_fun hef (b i),hBi]
      simp only [hfield]
      rfl
    intro h
    apply O.nonvanishing (f x)
    apply ContinuousAlternatingMap.ext
    intro v
    rw [evaluated_top_form_basis_det c _ v,hBasis,h,zero_mul]
    rfl
  have hdf := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hVec (i : Fin 4) : ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ,Model 4)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model 4) (f y) (mfderiv I (𝓡 4) f y (axis i))) x := by
    let t (y : Model 4) : TangentBundle I (Model 4) := ⟨y,axis i⟩
    have ht : ContMDiffAt I I.tangent ∞ t x :=
      (contMDiffAt_vectorSpace_iff_contDiffAt).mpr contDiffAt_const
    have hdfAt := (hdf (t x) hx).contMDiffAt ((hU.preimage
      (FiberBundle.continuous_proj (Model 4) (TangentSpace I))).mem_nhds hx)
    apply (hdfAt.comp x ht).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [t,tangentMapWithin,mfderivWithin_of_mem_nhds (hU.mem_nhds hy)]
    rfl
  exact ⟨hNonzero, (actual_orientation_evaluation_smoothAt O f x
    (fun y i => mfderiv I (𝓡 4) f y (axis i)) hfx hVec).continuousAt⟩

private theorem locally_regular_orientation_has_smooth_sign
    (ρ : Model 4 → ℝ) {U : Set (Model 4)}
    (hρ : ∀ x ∈ U, ρ x ≠ 0 ∧ ContinuousAt ρ x) :
    ContDiffOn ℝ ∞ (fun x => if 0 < ρ x then (1 : ℝ) else -1) U := by
  intro x hx
  obtain ⟨hne,hc⟩ := hρ x hx
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_gt_of_ne hne with hNeg|hPos
  · apply (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.tendsto (gt_mem_nhds hNeg)] with y hy
    exact ite_eq_right (not_lt_of_ge hy.le)
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.tendsto (lt_mem_nhds hPos)] with y hy
    exact ite_eq_left hy

end OrientationSmooth

section ActualCoverOrientation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Module
open scoped Matrix MatrixOrder

private theorem normal_vector_axis_cover_det (ν : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z).toLinearMap.det = (ν : ℝ) := by
  let B₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let B₄ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let split : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let L := fderiv ℝ (coverMap ν) (ASDGeometry.normalProjection z)
  have hL : fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z =
      ASDGeometry.tangentialProjection + ASDGeometry.normalInclusion.comp
        (L.comp ASDGeometry.normalProjection) := by
    apply HasFDerivAt.fderiv
    exact ASDGeometry.tangentialProjection.hasFDerivAt.add
      (ASDGeometry.normalInclusion.hasFDerivAt.comp z
        ((((coverMap_contDiffAt ν hz).differentiableAt (by simp)).hasFDerivAt).comp z
          ASDGeometry.normalProjection.hasFDerivAt))
  let C := LinearMap.toMatrix B₂ B₂ L.toLinearMap
  let D := LinearMap.toMatrix B₄ B₄
    (ASDGeometry.tangentialProjection + ASDGeometry.normalInclusion.comp
      (L.comp ASDGeometry.normalProjection)).toLinearMap
  have idxL₀ : split (Sum.inl 0) = 0 := rfl
  have idxL₁ : split (Sum.inl 1) = 1 := rfl
  have idxR₀ : split (Sum.inr 0) = 2 := rfl
  have idxR₁ : split (Sum.inr 1) = 3 := rfl
  have normalL (i : Fin 2) : ASDGeometry.normalProjection (B₄ (split (Sum.inl i))) = 0 := by
    rw [actual_normal_projection_coordinates]
    fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [B₄,idxL₀,idxL₁,PiLp.single_apply]
  have normalR (i : Fin 2) : ASDGeometry.normalProjection (B₄ (split (Sum.inr i))) = B₂ i := by
    rw [actual_normal_projection_coordinates]
    fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [B₄,B₂,idxR₀,idxR₁,PiLp.single_apply]
  have entries (i j : Fin 2 ⊕ Fin 2) :
      (Matrix.reindex split.symm split.symm D) i j =
        (ASDGeometry.tangentialProjection (B₄ (split j)) +
          ASDGeometry.normalInclusion (L (ASDGeometry.normalProjection (B₄ (split j))))).ofLp (split i) := by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      D, LinearMap.toMatrix_apply, B₄, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rfl
  have normalIn (v : Model 2) : ASDGeometry.normalInclusion v = WithLp.toLp 2 ![0,0,v 0,v 1] := by
    ext i
    fin_cases i <;> simp [ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]
  have tangent (v : Model 4) : ASDGeometry.tangentialProjection v = WithLp.toLp 2 ![v 0,v 1,0,0] := by
    ext i
    fin_cases i <;> simp [ASDGeometry.tangentialProjection,EuclideanSpace.inner_single_left]
  have hblock : Matrix.reindex split.symm split.symm D =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 C := by
    ext i j
    rw [entries]
    rcases j with j|j
    · rw [normalL j,map_zero]
      rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
        norm_num [tangent,idxL₀,idxL₁,idxR₀,idxR₁,B₄,Matrix.one_apply,PiLp.single_apply]
    · rw [normalR j]
      rcases i with i|i <;> fin_cases i <;> fin_cases j <;>
        norm_num [normalIn,tangent,idxL₀,idxL₁,idxR₀,idxR₁,B₂,B₄,C,LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply,PiLp.single_apply]
  rw [hL,← LinearMap.det_toMatrix B₄]
  change Matrix.det D = _
  rw [← Matrix.det_reindex_self split.symm D,hblock,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul]
  change (LinearMap.toMatrix B₂ B₂ L.toLinearMap).det = _
  rw [LinearMap.det_toMatrix]
  exact normal_cover_det ν hz

set_option linter.style.haveILetI false in
private theorem native_ambient_inclusion_orientation_ne_zero
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ q : ASDGeometry.Complement G,
    ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) ≠ 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ inc q :=
    IsImmersionAtOfComplement.of_opens G.complementOpen q
  have hi := open_immersion_has_invertible_differential inc
    G.complementOpen.isOpen.isOpenEmbedding_subtypeVal q hImm.isImmersionAt
  obtain ⟨e,he⟩ := hi
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    ((ASDGeometry.tangentCoordinates G q).symm.trans e).toLinearEquiv
  intro h
  have hB : G.ambientOrientation.topForm q.val B = 0 := by
    change G.ambientOrientation.topForm q.val
      (fun i => e (ASDGeometry.tangentFrame G q i)) = 0
    have hE (i : Fin 4) :
        e (ASDGeometry.tangentFrame G q i) =
          mfderiv (𝓡 4) (𝓡 4) inc q (ASDGeometry.tangentFrame G q i) :=
      DFunLike.congr_fun he _
    simp only [hE]
    exact h
  apply G.ambientOrientation.nonvanishing q.val
  apply ContinuousAlternatingMap.ext
  intro v
  rw [evaluated_top_form_basis_det B _ v,hB,zero_mul]
  rfl

set_option linter.style.haveILetI false in
private theorem actual_uniformizing_orientation_has_smooth_sign
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (C : ASDGeometry.AdaptedNormalChart G) (ν : ℕ) (hν : 0 < ν) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ σ : Model 4 → ℝ,
      ContDiffOn ℝ ∞ σ (ASDGeometry.uniformizingSource G ν C) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
        σ z.val =
          if 0 < ASDGeometry.orientationForm G (ASDAdjoint.coverPoint ν C z)
              (fun i => ASDAdjoint.coverTangent ν C z (axis i)) then 1 else -1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let I := 𝓘(ℝ,Model 4)
  let α := ASDGeometry.normalUniformizingCoordinates ν
  let U := ASDGeometry.uniformizingSource G ν C
  let φ := C.chart
  let w (x : Model 4) (v : Model 4) := mfderiv I (𝓡 4) φ x v
  let ρ (x : Model 4) := G.ambientOrientation.topForm (φ x) (fun i => w x (B i))
  have hφ : ContMDiffOn I (𝓡 4) ∞ φ φ.source := C.smooth
  have hEnt (x : Model 4) (hx : x ∈ φ.source) : ContMDiffAt I (𝓡 4) ∞ φ x :=
    (hφ x hx).contMDiffAt (φ.open_source.mem_nhds hx)
  have hInv (x : Model 4) (hx : x ∈ φ.source) : (mfderiv I (𝓡 4) φ x).IsInvertible :=
    original_smooth_local_coordinate_mfderiv_invertible φ x hx (hEnt x hx)
      ((C.smooth_inverse (φ x) (φ.map_source hx)).contMDiffAt (φ.open_target.mem_nhds (φ.map_source hx)))
  have hρ : ∀ x ∈ φ.source, ρ x ≠ 0 ∧ ContinuousAt ρ x := by
    simpa only [ρ,w,B,OrthonormalBasis.coe_toBasis,axis,EuclideanSpace.basisFun_apply] using
      (actual_chart_orientation_coefficient_regular G.ambientOrientation φ φ.source φ.open_source hφ hInv)
  let σ (z : Model 4) : ℝ := if 0 < ρ (α z) then 1 else -1
  refine ⟨σ,locally_regular_orientation_has_smooth_sign (ρ ∘ α) ?_,?_⟩
  · intro z hz
    obtain ⟨hne,hc⟩ := hρ (α z) hz
    exact ⟨hne,hc.comp ((ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousAt)⟩
  · intro z
    let q := ASDAdjoint.coverPoint ν C z
    let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
    let L := fderiv ℝ α z.val
    have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ inc q :=
      IsImmersionAtOfComplement.of_opens G.complementOpen q
    have hi := open_immersion_has_invertible_differential inc
      G.complementOpen.isOpen.isOpenEmbedding_subtypeVal q hImm.isImmersionAt
    have hU := (actual_off_axis_source_iff C z.val).mp z.property
    have hn := ASDGeometry.normalUniformizingCoordinates_contDiffAt ν hU.2
    have hD (i : Fin 4) : mfderiv (𝓡 4) (𝓡 4) inc q
        (ASDAdjoint.coverTangent ν C z (axis i)) = w (α z.val) (L (B i)) := by
      let incD : Model 4 →L[ℝ] Model 4 := mfderiv (𝓡 4) (𝓡 4) inc q
      let u : Model 4 := ASDGeometry.uniformizingDerivative G ν C z.val (axis i)
      have hInv : incD.IsInvertible := hi
      have hInvApply : incD (incD.inverse u) = u :=
        (hInv.inverse_apply_eq.mp (rfl : incD.inverse u = incD.inverse u)).symm
      have hBi : B i = axis i := by
        simp only [B,OrthonormalBasis.coe_toBasis,axis,EuclideanSpace.basisFun_apply]
      have hComp := mfderiv_comp_apply z.val
        ((hEnt _ hU.1).mdifferentiableAt (by simp)) (hn.contMDiffAt.mdifferentiableAt (by simp)) (axis i)
      rw [mfderiv_eq_fderiv] at hComp
      change incD (incD.inverse u) = w (α z.val) (L (B i))
      rw [hInvApply,hBi]
      exact hComp
    let O := (G.ambientOrientation.topForm q.val).compContinuousLinearMap (mfderiv I (𝓡 4) φ (α z.val))
    have hO : ASDGeometry.orientationForm G q (fun i => ASDAdjoint.coverTangent ν C z (axis i)) =
        ρ (α z.val) * (ν : ℝ) := by
      change G.ambientOrientation.topForm q.val (fun i => mfderiv (𝓡 4) (𝓡 4) inc q
        (ASDAdjoint.coverTangent ν C z (axis i))) = _
      simp only [hD]
      change O (L.toLinearMap ∘ B) = _
      calc
        O (L.toLinearMap ∘ B) = O B * B.det (L.toLinearMap ∘ B) :=
          evaluated_top_form_basis_det B O (L.toLinearMap ∘ B)
        _ = _ := by
          rw [B.det_comp,B.det_self,mul_one]
          change ρ (α z.val) * (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val).toLinearMap.det = _
          rw [normal_vector_axis_cover_det ν z.val hU.2]
    rw [hO]
    have hpos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
    simp only [σ, mul_pos_iff_of_pos_right hpos]

end ActualCoverOrientation

section HodgeScalarSmooth
open scoped Matrix MatrixOrder
private abbrev NativeGram4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem native_gram_det_smooth {V : Set (Model 4)} {g : Model 4 → NativeGram4}
    (hg : ContDiffOn ℝ ∞ g V) : ContDiffOn ℝ ∞ (fun x => (g x).det) V := by
  simp_rw [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  apply contDiffOn_prod
  intro i _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hg (σ i))) i

private theorem native_gram_adj_smooth {V : Set (Model 4)} {g : Model 4 → NativeGram4}
    (hg : ContDiffOn ℝ ∞ g V) : ContDiffOn ℝ ∞ (fun x => (g x).adjugate) V := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply native_gram_det_smooth (g := fun x => (g x).updateRow j (Pi.single i (1 : ℝ)))
  apply contDiffOn_pi.mpr
  intro r
  apply contDiffOn_pi.mpr
  intro s
  by_cases h : r = j
  · subst r
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne h] using (contDiffOn_pi.mp (contDiffOn_pi.mp hg r) s)

private theorem native_gram_inv_smooth {V : Set (Model 4)} {g : Model 4 → NativeGram4}
    (hg : ContDiffOn ℝ ∞ g V) (hpos : ∀ x ∈ V, (g x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) V := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((native_gram_det_smooth hg).inv (fun x hx => (hpos x hx).det_pos.ne')).smul (native_gram_adj_smooth hg)

private theorem physical_hodge_coeff_smooth {V : Set (Model 4)} {g : Model 4 → NativeGram4}
    (hg : ContDiffOn ℝ ∞ g V) (hpos : ∀ x ∈ V, (g x).PosDef) (i j : Fin 6) :
    ContDiffOn ℝ ∞ (fun x =>
      FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (g x) i j) V := by
  simp_rw [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.1]
  apply ((native_gram_det_smooth hg).sqrt (fun x hx => (hpos x hx).det_pos.ne')).mul
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  exact (((contDiffOn_pi.mp (contDiffOn_pi.mp (native_gram_inv_smooth hg hpos) _) _).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp (native_gram_inv_smooth hg hpos) _) _))).mul contDiffOn_const

end HodgeScalarSmooth

section CoverSelfDualRead
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Matrix MatrixOrder
open private alternating_pair_expansion from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

private def modelTwoFormBasis (j : Fin 6) : Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
  realCovectorWedge (innerSL ℝ (axis (ASDGeometry.pairFirst j)))
    (innerSL ℝ (axis (ASDGeometry.pairSecond j)))

private theorem modelTwoFormBasis_read (j k : Fin 6) :
    modelTwoFormBasis j ![axis (ASDGeometry.pairFirst k),axis (ASDGeometry.pairSecond k)] =
      if j = k then (1 : ℝ) else 0 := by
  rw [modelTwoFormBasis,wedge_value]
  fin_cases j <;> fin_cases k <;>
    norm_num [axis, ASDGeometry.pairFirst, ASDGeometry.pairSecond, EuclideanSpace.inner_single_left,
      PiLp.single_apply]

private def modelHodgeTensor
    (A : Matrix (Fin 4) (Fin 4) ℝ) (sgn : ℝ) (T : Model 4 [×2]→L[ℝ] AdModel) :
    Model 4 [⋀^Fin 2]→L[ℝ] AdModel :=
  ∑ j : Fin 6, (modelTwoFormBasis j).smulRight
    (sgn • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A j k •
      T ![axis (ASDGeometry.pairFirst k),axis (ASDGeometry.pairSecond k)])

private theorem modelHodgeTensor_read
    (A : Matrix (Fin 4) (Fin 4) ℝ) (sgn : ℝ) (T : Model 4 [×2]→L[ℝ] AdModel) (j : Fin 6) :
    modelHodgeTensor A sgn T ![axis (ASDGeometry.pairFirst j),axis (ASDGeometry.pairSecond j)] =
    sgn • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A j k •
      T ![axis (ASDGeometry.pairFirst k),axis (ASDGeometry.pairSecond k)] := by
  simp only [modelHodgeTensor,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smulRight_apply,
    modelTwoFormBasis_read,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem alternating_twoforms_agree_on_pairs
    (T Q : Model 4 [⋀^Fin 2]→L[ℝ] AdModel)
    (h : ∀ j : Fin 6,
      T ![axis (ASDGeometry.pairFirst j),axis (ASDGeometry.pairSecond j)] =
      Q ![axis (ASDGeometry.pairFirst j),axis (ASDGeometry.pairSecond j)]) :
    T = Q := by
  have hAll (i j : Fin 4) : T ![axis i,axis j] = Q ![axis i,axis j] := by
    rw [alternating_pair_expansion T axis i j,alternating_pair_expansion Q axis i j]
    simp only [h]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, ← coordinate_sum (v 0), ← coordinate_sum (v 1)]
  rw [show T ![∑ i, (v 0).ofLp i • axis i, ∑ j, (v 1).ofLp j • axis j] =
      ∑ i : Fin 4, ∑ j : Fin 4, ((v 0).ofLp i * (v 1).ofLp j) • T ![axis i,axis j]
    from bilinear_slots T.toContinuousMultilinearMap axis _ _,
    show Q ![∑ i, (v 0).ofLp i • axis i, ∑ j, (v 1).ofLp j • axis j] =
      ∑ i : Fin 4, ∑ j : Fin 4, ((v 0).ofLp i * (v 1).ofLp j) • Q ![axis i,axis j]
    from bilinear_slots Q.toContinuousMultilinearMap axis _ _]
  simp only [hAll]

private theorem modelHodgeTensor_smooth
    (A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (sgn : Model 4 → ℝ)
    (θ : Model 4 → (Model 4 [×2]→L[ℝ] AdModel)) (U : Set (Model 4))
    (hA : ∀ j k : Fin 6, ContDiffOn ℝ ∞
      (fun x => FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (A x) j k) U)
    (hsgn : ContDiffOn ℝ ∞ sgn U) (hθ : ContDiffOn ℝ ∞ θ U) :
    ContDiffOn ℝ ∞ (fun x => (modelHodgeTensor (A x) (sgn x) (θ x)).toContinuousMultilinearMap) U := by
  classical
  have aux (z : Model 4) :
      (modelHodgeTensor (A z) (sgn z) (θ z)).toContinuousMultilinearMap =
        ∑ j : Fin 6, (modelTwoFormBasis j).toContinuousMultilinearMap.smulRight
          (sgn z • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (A z) j k •
            θ z ![axis (ASDGeometry.pairFirst k),axis (ASDGeometry.pairSecond k)]) := by
    change (ContinuousAlternatingMap.toContinuousMultilinearMapLinear (R := ℝ))
      (modelHodgeTensor (A z) (sgn z) (θ z)) = _
    rw [modelHodgeTensor, map_sum]
    rfl
  simp_rw [aux]
  apply ContDiffOn.sum
  intro j _
  let W := (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Model 4) AdModel)
    (modelTwoFormBasis j).toContinuousMultilinearMap
  change ContDiffOn ℝ ∞ (fun z => W (sgn z • ∑ k : Fin 6,
    FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (A z) j k •
      θ z ![axis (ASDGeometry.pairFirst k),axis (ASDGeometry.pairSecond k)])) U
  apply W.contDiff.comp_contDiffOn
  apply hsgn.smul
  apply ContDiffOn.sum
  intro k _
  let ev : (Model 4 [×2]→L[ℝ] AdModel) →L[ℝ] AdModel :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdModel
      ![axis (ASDGeometry.pairFirst k),axis (ASDGeometry.pairSecond k)]
  let Z := (Model 4 [×2]→L[ℝ] AdModel)
  have hEv : ContDiff ℝ ∞ (ev : Z → AdModel) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Z) (F := AdModel) (n := (∞ : ℕ∞ω)) ev
  have he : ContDiffOn ℝ ∞ (fun x => ev (θ x)) U := hEv.comp_contDiffOn hθ
  exact (hA j k).smul he

set_option linter.style.haveILetI false in
private theorem exact_cover_hodge_read
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (g : ASDGeometry.Metric G)
    (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (U : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] AdModel),
      let J := fun j : Fin 4 => e (axis j)
      let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (ASDGeometry.tangentCoordinates G q (J j)).ofLp i
      let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (J i) (J j)
      Matrix.PosDef A →
      ∀ sgn : ℝ, ASDGeometry.volumeCoefficient G g q * M.det = sgn * Real.sqrt A.det →
      let localF := U.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        ((F q).compContinuousLinearMap e.toContinuousLinearMap)
      modelHodgeTensor A sgn localF.toContinuousMultilinearMap =
        U.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
          ((ASDGeometry.hodgeAt G g q (F q)).compContinuousLinearMap e.toContinuousLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q e U J M A hPos sgn hVol localF
  apply alternating_twoforms_agree_on_pairs
  intro j
  rw [modelHodgeTensor_read]
  have h := congrArg U (hodge_in_physical_axes G g q e (F q) hPos sgn hVol j)
  simp only [map_smul,map_sum] at h
  have hVec (i k : Fin 4) :
      ((e : Model 4 → _) ∘ ![axis i,axis k]) = ![e (axis i),e (axis k)] := by
    funext l
    fin_cases l <;> rfl
  simpa only [A, localF, ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hVec] using h.symm

end CoverSelfDualRead

section OrdinarySelfDual
open Module CovariantSobolev
open scoped Matrix MatrixOrder
open private alternating_pair_expansion pairSign
  from KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

set_option linter.style.haveILetI false in
private theorem same_self_dual_part_is_native_smooth
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel (fun q => (F q).toContinuousMultilinearMap) →
    SmoothTensor ASDAdjoint.AdjointModel
      (fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hF a β
  let P := ASDGeometry.Complement G
  let I := 𝓘(ℝ,Model 4)
  let c := extChartAt (𝓡 4) a
  let φ := c.symm
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let V := c.target ∩ φ ⁻¹' e.baseSet
  let incl : P → Completion.Ambient d := Subtype.val
  let f := incl ∘ φ
  let A := chartMetric g a
  let sign (x : Model 4) : ℝ :=
    if 0 < G.ambientOrientation.topForm (f x) (fun i => mfderiv I (𝓡 4) f x (axis i)) then 1 else -1
  have hc : ContMDiffOn I (𝓡 4) ∞ φ c.target := contMDiffOn_extChartAt_symm a
  have hct : IsOpen c.target := isOpen_extChartAt_target a
  have hi (x : Model 4) (hx : x ∈ c.target) : (mfderiv I (𝓡 4) φ x).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := a) hx
    simpa only [ModelWithCorners.range_eq_univ,mfderivWithin_univ] using h
  have hInc (q : P) : (mfderiv (𝓡 4) (𝓡 4) incl q).IsInvertible := by
    have hImm : IsImmersionAtOfComplement PUnit.{1} (𝓡 4) (𝓡 4) ∞ incl q :=
      IsImmersionAtOfComplement.of_opens G.complementOpen q
    exact open_immersion_has_invertible_differential incl
      G.complementOpen.isOpen.isOpenEmbedding_subtypeVal q hImm.isImmersionAt
  have hIn : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
  have hf : ContMDiffOn I (𝓡 4) ∞ f c.target := hIn.comp_contMDiffOn hc
  have hDiff (x : Model 4) (hx : x ∈ c.target) :
      mfderiv I (𝓡 4) f x = (mfderiv (𝓡 4) (𝓡 4) incl (φ x)).comp (mfderiv I (𝓡 4) φ x) :=
    mfderiv_comp x (hIn.contMDiffAt.mdifferentiableAt (by simp))
      (((hc x hx).contMDiffAt (hct.mem_nhds hx)).mdifferentiableAt (by simp))
  have hSig : ContDiffOn ℝ ∞ sign V :=
    (locally_regular_orientation_has_smooth_sign _
      (actual_chart_orientation_coefficient_regular G.ambientOrientation f c.target hct hf
        (fun x hx => by rw [hDiff x hx]; exact (hInc (φ x)).comp (hi x hx)))).mono inter_subset_left
  have hA : ContDiffOn ℝ ∞ A c.target := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact g.coefficients_smooth a i j
  let FinPair (l : Fin 6) : Fin 2 → Fin 4 := ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]
  let read (β : Fin 2 → Fin 4) (x : Model 4) :=
    (e ⟨φ x,F (φ x) (fun j => chartFrame a x (β j))⟩).2
  let H (l : Fin 6) (x : Model 4) := sign x •
    ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (A x) l k •
      read (FinPair k) x
  have hH (l : Fin 6) : ContDiffOn ℝ ∞ (H l) V := by
    apply hSig.smul
    apply ContDiffOn.sum
    intro k _
    exact (physical_hodge_coeff_smooth (hA.mono inter_subset_left)
      (fun x hx => ChartLeviCivita.chartMetric_posDef g a x hx.1) l k).smul (hF a (FinPair k))
  have hRead (x : Model 4) (hx : x ∈ V) (l : Fin 6) :
      (e ⟨φ x, ASDGeometry.hodgeAt G g (φ x) (F (φ x))
        (fun j => chartFrame a x (FinPair l j))⟩).2 = H l x := by
    obtain ⟨Eₓ,hEₓ⟩ := hi x hx.1
    have hChart (i : Fin 4) : chartFrame a x i = Eₓ (axis i) := by
      calc
        _ = mfderiv I (𝓡 4) φ x (axis i) := by
          simp only [chartFrame,φ,c,axis,EuclideanSpace.basisFun_apply]
          rfl
        _ = Eₓ (axis i) := (DFunLike.congr_fun hEₓ _).symm
    have hAG : (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j))) = A x := by
      ext i j
      rw [← hChart,← hChart]
      rfl
    have hSignEq : sign x =
        if 0 < ASDGeometry.orientationForm G (φ x) (fun i => Eₓ (axis i)) then 1 else -1 := by
      have hVec (i : Fin 4) : mfderiv I (𝓡 4) f x (axis i) =
          mfderiv (𝓡 4) (𝓡 4) incl (φ x) (Eₓ (axis i)) := by
        rw [hDiff x hx.1]
        change mfderiv (𝓡 4) (𝓡 4) incl (φ x) (mfderiv I (𝓡 4) φ x (axis i)) = _
        exact congrArg (fun y : Model 4 => mfderiv (𝓡 4) (𝓡 4) incl (φ x) y)
          (DFunLike.congr_fun hEₓ _).symm
      simp only [sign,hVec]
      rfl
    have hAP : Matrix.PosDef (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j))) := by
      rw [hAG]
      exact ChartLeviCivita.chartMetric_posDef g a x hx.1
    have hv := physical_volume_coefficient_in_actual_axes G g (φ x) Eₓ hAP
      (native_ambient_inclusion_orientation_ne_zero G (φ x))
    have hv' : ASDGeometry.volumeCoefficient G g (φ x) *
        Matrix.det (fun i j => (ASDGeometry.tangentCoordinates G (φ x) (Eₓ (axis j))).ofLp i) =
        sign x * Real.sqrt (Matrix.det (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j)))) := by
      rw [hSignEq]
      exact hv
    have hExact := hodge_in_physical_axes G g (φ x) Eₓ (F (φ x)) hAP (sign x) hv' l
    change ASDGeometry.hodgeAt G g (φ x) (F (φ x))
        ![Eₓ (axis (ASDGeometry.pairFirst l)),Eₓ (axis (ASDGeometry.pairSecond l))] =
      sign x • ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
        (fun i j => g.tensor (φ x) (Eₓ (axis i)) (Eₓ (axis j))) l k •
          F (φ x) ![Eₓ (axis (ASDGeometry.pairFirst k)),Eₓ (axis (ASDGeometry.pairSecond k))] at hExact
    rw [hAG] at hExact
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx.2]
    change e.continuousLinearMapAt ℝ (φ x)
      (ASDGeometry.hodgeAt G g (φ x) (F (φ x))
        ![chartFrame a x (ASDGeometry.pairFirst l),chartFrame a x (ASDGeometry.pairSecond l)]) = _
    rw [hChart,hChart,hExact,map_smul,map_sum]
    apply congrArg (fun t => sign x • t)
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,← hChart,← hChart]
    congr 1
    have hPair : (fun i => chartFrame a x (FinPair k i)) =
        ![chartFrame a x (ASDGeometry.pairFirst k),chartFrame a x (ASDGeometry.pairSecond k)] := by
      funext i
      fin_cases i <;> rfl
    simpa only [read,hPair] using
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx.2
        (F (φ x) ![chartFrame a x (ASDGeometry.pairFirst k),chartFrame a x (ASDGeometry.pairSecond k)]))
  have hh : ContDiffOn ℝ ∞ (fun x =>
      (1 / 2 : ℝ) • (read β x + ∑ l : Fin 6, pairSign (β 0) (β 1) l • H l x)) V := by
    apply ContDiffOn.const_smul (1 / 2 : ℝ)
    apply (hF a β).add
    exact ContDiffOn.sum (fun l _ => (hH l).const_smul (pairSign (β 0) (β 1) l))
  apply hh.congr
  intro x hx
  change (e ⟨φ x,(ASDClosedGraph.selfDualPart E g F (φ x)) (fun j => chartFrame a x (β j))⟩).2 = _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx.2]
  simp only [ASDClosedGraph.selfDualPart,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,map_smul,map_add]
  congr 1
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx.2]
  congr 1
  have hβ : (fun j => chartFrame a x (β j)) = ![chartFrame a x (β 0),chartFrame a x (β 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [hβ,alternating_pair_expansion (ASDGeometry.hodgeAt G g (φ x) (F (φ x))) (chartFrame a x),map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul]
  congr 1
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx.2]
  exact hRead x hx l

end OrdinarySelfDual

section ActualSelfDualCover
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Matrix MatrixOrder
open private cover_gram_is_metric_gram
  from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

set_option linter.style.haveILetI false in
private theorem same_self_dual_part_is_orbifold_smooth
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (hν : 0 < ν) (hGeom : S.GeometryConditions)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (F q).toContinuousMultilinearMap)) :
    ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 2
      (fun q => (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q).toContinuousMultilinearMap) := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let pc := ASDAdjoint.coverPoint ν C.chart
  let T := fun q => (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap
  obtain ⟨B,gc,hB,hMetric,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
  obtain ⟨θ,hθ,hRead,_⟩ := hOrb s
  obtain ⟨σ,hσ,hSign⟩ := actual_uniformizing_orientation_has_smooth_sign C.chart ν hν
  let A : Model 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun x i j => originalCoverMetricLinear gc x (axis i) (axis j)
  have hAs : ContDiffOn ℝ ∞ A U := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (original_cover_metric_pairing_smooth gc (axis i) (axis j)).contDiffOn
  have hAP (x : Model 4) (hx : x ∈ U) : Matrix.PosDef (A x) := by
    rw [show A x = CovariantSobolev.metricGram gc x from cover_gram_is_metric_gram gc x]
    exact CFCMetricReadout.metricGram_posDef gc x
  let ψ : Model 4 → (Model 4 [×2]→L[ℝ] AdModel) := fun x =>
    (1 / 2 : ℝ) • (θ x + (modelHodgeTensor (A x) (σ x) (θ x)).toContinuousMultilinearMap)
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    (hθ.add (modelHodgeTensor_smooth A σ θ U
      (fun j k => physical_hodge_coeff_smooth hAs hAP j k) hσ hθ)).const_smul (1 / 2 : ℝ)
  apply smooth_native_cover_read_is_actual_deck_equivariant E C 2 T ψ hψ
  intro z v
  have hTan := same_original_normal_cover_tangent_equiv G ν S.metricData hGeom.metric s
  rw [← hGeom.atlasReduction.1 s] at hTan
  obtain ⟨e,he⟩ := hTan z
  let f := C.fiberIsometry z
  let q := pc z
  have hA (i j : Fin 4) : A z.val i j = g.tensor q (e (axis i)) (e (axis j)) := by
    change originalCoverMetricLinear gc z.val _ _ = _
    rw [original_cover_metric_linear_value,hMetric z _ _,he,he]
  have hAEq : A z.val = fun i j => g.tensor q (e (axis i)) (e (axis j)) := by
    ext i j
    exact hA i j
  have hPos : Matrix.PosDef (fun i j => g.tensor q (e (axis i)) (e (axis j))) :=
    hAEq ▸ hAP z.val z.property.1
  have hV := physical_volume_coefficient_in_actual_axes G g q e hPos
    (native_ambient_inclusion_orientation_ne_zero G q)
  have hSign' : σ z.val =
      if 0 < ASDGeometry.orientationForm G q (fun i => e (axis i)) then 1 else -1 := by
    simpa only [he] using hSign z
  have hVol : ASDGeometry.volumeCoefficient G g q *
      Matrix.det (fun i j => (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i) =
      σ z.val * Real.sqrt (Matrix.det (fun i j => g.tensor q (e (axis i)) (e (axis j)))) := by
    rw [hSign']
    exact hV
  let θF := f.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
    ((F q).compContinuousLinearMap e.toContinuousLinearMap)
  have hEθ : θ z.val = θF.toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro v₀
    change θ z.val v₀ = f (F q (fun i => e (v₀ i)))
    have hread := hRead z v₀
    change θ z.val v₀ = f (F q (fun i => ASDAdjoint.coverTangent ν C.chart z (v₀ i))) at hread
    have hvec : (fun i => e (v₀ i)) =
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v₀ i)) := funext (fun i => he (v₀ i))
    rw [hvec]
    exact hread
  have hH := exact_cover_hodge_read E g F q e f hPos (σ z.val) hVol
  have hH' : modelHodgeTensor (A z.val) (σ z.val) (θ z.val) =
      f.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
        ((ASDGeometry.hodgeAt G g q (F q)).compContinuousLinearMap e.toContinuousLinearMap) := by
    rw [hAEq,hEθ]
    exact hH
  let w := fun i => ASDAdjoint.coverTangent ν C.chart z (v i)
  have hθv : θ z.val v = f (F q w) := hRead z v
  have hHv : modelHodgeTensor (A z.val) (σ z.val) (θ z.val) v =
      f (ASDGeometry.hodgeAt G g q (F q) w) := by
    calc
      _ = (f.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap
          ((ASDGeometry.hodgeAt G g q (F q)).compContinuousLinearMap e.toContinuousLinearMap)) v :=
        DFunLike.congr_fun hH' v
      _ = _ := by
        change f (ASDGeometry.hodgeAt G g q (F q) (fun i => e (v i))) = _
        have hvec : (fun i => e (v i)) = w := funext (fun i => he (v i))
        rw [hvec]
  change (1 / 2 : ℝ) • (θ z.val v + modelHodgeTensor (A z.val) (σ z.val) (θ z.val) v) =
    f (ASDClosedGraph.selfDualPart E g F q w)
  rw [hθv, hHv]
  simp only [ASDClosedGraph.selfDualPart, ContinuousAlternatingMap.smul_apply,map_smul]
  change _ = (1 / 2 : ℝ) • f (F q w + ASDGeometry.hodgeAt G g q (F q) w)
  rw [map_add]

end ActualSelfDualCover

section PositivePhysicalFrame
open scoped Matrix MatrixOrder

set_option linter.style.haveILetI false in
private theorem oriented_orthonormal_hodge
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (g : ASDGeometry.Metric G)
    (F : ASDClosedGraph.TwoForm E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q),
      (∀ i j : Fin 4, g.tensor q (e (axis i)) (e (axis j)) = if i = j then 1 else 0) →
      0 < ASDGeometry.orientationForm G q (fun i => e (axis i)) →
      ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g q (F q)
          ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))] =
        F q ![e (axis (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))),
              e (axis (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)))] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q e hGram hOr l
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (e (axis i)) (e (axis j))
  have hA : A = 1 := by
    ext i j
    exact (hGram i j).trans (Matrix.one_apply (i := i) (j := j)).symm
  have hP : Matrix.PosDef A := by
    rw [hA]
    exact Matrix.PosDef.one
  have hV := physical_volume_coefficient_in_actual_axes G g q e hP
    (native_ambient_inclusion_orientation_ne_zero G q)
  change _ = (if 0 < ASDGeometry.orientationForm G q (fun i => e (axis i))
    then (1 : ℝ) else -1) * Real.sqrt A.det at hV
  rw [ite_eq_left hOr] at hV
  rw [hodge_in_physical_axes G g q e (F q) hP 1 hV l]
  change (1 : ℝ) • (∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k • _) = _
  rw [hA, one_smul]
  simp only [FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient_exact.2.1,
    ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end PositivePhysicalFrame

set_option linter.style.haveILetI false in
theorem the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let TForm := ASDClosedGraph.TwoForm E;
  let asTensor := fun (F : TForm) (q : P) => (F q).toContinuousMultilinearMap;
  let selfDual := fun (F : TForm) (q : P) =>
    (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap;
  let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ∀ F : TForm,
    (∀ (q : P) (e : Model 4 ≃L[ℝ] Tan q),
      (∀ i j : Fin 4, g.tensor q (e (axis i)) (e (axis j)) = if i = j then 1 else 0) →
      0 < ASDGeometry.orientationForm G q (fun i => e (axis i)) →
      ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g q (F q)
          ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))] =
        F q ![e (axis (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))),
              e (axis (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)))]) ∧
    (CovariantSobolev.SmoothTensor ad (asTensor F) →
      CovariantSobolev.SmoothTensor ad (selfDual F)) ∧
    (ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (asTensor F) →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (selfDual F)) := by

  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  dsimp only
  intro hν hGeom F
  exact ⟨oriented_orthonormal_hodge S.bundle S.metricData.metric F,
    same_self_dual_part_is_native_smooth S.bundle S.adjoint S.metricData.metric F,
    same_self_dual_part_is_orbifold_smooth S hν hGeom F⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
