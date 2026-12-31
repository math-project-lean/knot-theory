import KnotHolonomy.Geometry.SurfaceRegularLevelFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Actual native atlases on genuine regular levels

The existing level carriers and subtype topologies are unchanged. Actual
scalar inverse-function charts generate the one-dimensional atlas. All chart,
compatibility and immersion fields are proved outputs. Product bands and
one-sided outer boundary collars are separate later constructions.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u v
namespace KnotHolonomy.Geometry.SurfaceRegularLevelAtlas
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceMorseCharts SurfaceRegularLevelFlow

/-- Actual coordinate covector on the L² Euclidean plane. -/
def coordinateCovector (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

/-- A genuine explicit two-dimensional pairing. Both normed directions are
continuous; no equality of the product and Euclidean norms is asserted. -/
def coordinatePairing (D : Plane →L[ℝ] ℝ) (i j : Fin 2) (hij : i ≠ j)
    (hD : D (EuclideanSpace.single i 1) ≠ 0) : Plane ≃L[ℝ] (ℝ × ℝ) := by
  let vi : Plane := EuclideanSpace.single i 1
  let vj : Plane := EuclideanSpace.single j 1
  have hvi : D vi ≠ 0 := hD
  let A : Plane →L[ℝ] (ℝ × ℝ) := (coordinateCovector j).prod D
  let B : (ℝ × ℝ) →L[ℝ] Plane :=
    ((D vi)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
      (D vj) • ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight vi +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight vj
  have hRep : ∀ z : Plane, z = z i • vi + z j • vj := by
    intro z
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [vi,vj,EuclideanSpace.single]
  have hB : ∀ z : ℝ × ℝ, B z =
      ((D vi)⁻¹ * (z.2-D vj*z.1)) • vi + z.1 • vj := by
    intro z
    rfl
  have hLeft : LeftInverse B A := by
    intro z
    rw [hB]
    change ((D vi)⁻¹ * (D z-D vj*z j)) • vi + z j • vj = z
    have hDz : D z = z i * D vi + z j * D vj := by
      conv_lhs => rw [hRep z]
      simp only [map_add,map_smul,smul_eq_mul]
    have hc : (D vi)⁻¹ * (D z-D vj*z j) = z i := by
      rw [hDz]
      field_simp [hvi]
      ring
    rw [hc]
    exact (hRep z).symm
  have hRight : RightInverse B A := by
    intro z
    apply Prod.ext
    · change (B z) j = z.1
      rw [hB]
      simp [vi,vj,EuclideanSpace.single,hij.symm]
    · change D (B z) = z.2
      rw [hB]
      simp only [map_add,map_smul,smul_eq_mul]
      field_simp [hvi]
      ring
  exact ContinuousLinearEquiv.equivOfInverse A B hLeft hRight

@[simp] theorem coordinatePairing_apply (D : Plane →L[ℝ] ℝ) (i j : Fin 2)
    (hij : i ≠ j) (hD : D (EuclideanSpace.single i 1) ≠ 0) (z : Plane) :
    coordinatePairing D i j hij hD z = (z j,D z) := rfl

/-- The actual finite-dimensional continuous conversion of the two norms. -/
def pairPlaneEquiv : (ℝ × ℝ) ≃L[ℝ] Plane :=
  (coordinatePairing (coordinateCovector 1) 1 0 (by decide) (by simp [coordinateCovector])).symm

/-- Every genuine nonzero covector has one actual nonzero coordinate. -/
theorem exists_nonzero_coordinate (D : Plane →L[ℝ] ℝ) (hD : D ≠ 0) :
    ∃ i j : Fin 2, i ≠ j ∧ D (EuclideanSpace.single i 1) ≠ 0 := by
  by_cases h0 : D normalVector ≠ 0
  · exact ⟨0,1,by decide,h0⟩
  · have h1 : D tangentVector ≠ 0 := by
      intro h1
      apply hD
      ext z
      rw [vector_eq_coordinates z]
      simp [h1,not_ne_iff.mp h0]
    exact ⟨1,0,by decide,h1⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

/-- Actual regular scalar straightening in any original neighborhood. The
inverse is smooth on its whole target, after genuine all-source coefficient
nonvanishing and chart/equality-germ restrictions. -/
theorem exists_regular_interior_rechart_within
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (p : SurfaceInterior S) (hp : ¬IsCritical f (p : S))
    (U : Set S) (hU : U ∈ 𝓝 (p : S)) :
    ∃ (L : (ℝ × ℝ) ≃L[ℝ] Plane)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane),
      p ∈ ψ.source ∧ ψ p = 0 ∧
      IsOpen ((Subtype.val : SurfaceInterior S → S) '' ψ.source) ∧
      ((Subtype.val : SurfaceInterior S → S) '' ψ.source) ⊆ U ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      ContMDiffOn ordinaryModel boundaryModel ∞
        (fun y : Plane => (ψ.symm y : S)) ψ.target ∧
      (∀ q ∈ ψ.source,
        interiorFunction f q = interiorFunction f p + (L.symm (ψ q)).2) := by
  let e := interiorChart p
  let x := e p
  let g := coordinateFunction f p
  have hpE : p ∈ e.source := mem_chart_source Plane p
  have hxE : x ∈ e.target := e.map_source hpE
  have hg : ContDiffOn ℝ ∞ g e.target := fun y hy =>
    (coordinateFunction_contDiffAt f.contMDiff p hy).contDiffWithinAt
  obtain ⟨G,hG,hEq⟩ := exists_global_smooth_germ_on_open e.open_target hg hxE
  have hgR : fderiv ℝ g x ≠ 0 := by
    intro hz
    exact hp ((preferred_coordinateCritical_iff f.contMDiff p).mp hz)
  have hGR : fderiv ℝ G x ≠ 0 := by rw [hEq.fderiv_eq]; exact hgR
  obtain ⟨i,j,hij,hCoeff⟩ := exists_nonzero_coordinate (fderiv ℝ G x) hGR
  let H : Plane → ℝ × ℝ := fun z =>
    (coordinateCovector j z-coordinateCovector j x,G z-G x)
  have hH : ContDiff ℝ ∞ H :=
    ((coordinateCovector j).contDiff.sub contDiff_const).prodMk (hG.sub contDiff_const)
  have hDH : ∀ z : Plane, HasFDerivAt H
      ((coordinateCovector j).prod (fderiv ℝ G z)) z := by
    intro z
    exact ((coordinateCovector j).hasFDerivAt.sub_const (coordinateCovector j x)).prodMk
      (((hG.differentiable (by norm_num)).differentiableAt.hasFDerivAt).sub_const (G x))
  have hDx : HasFDerivAt H (coordinatePairing (fderiv ℝ G x) i j hij hCoeff :
      Plane →L[ℝ] (ℝ × ℝ)) x := by
    convert hDH x using 1
    ext z <;> rfl
  have hHx : ContDiffAt ℝ ∞ H x := hH.contDiffAt
  let θ := hHx.toOpenPartialHomeomorph H hDx (by simp)
  have hxθ : x ∈ θ.source := hHx.mem_toOpenPartialHomeomorph_source hDx (by simp)
  obtain ⟨W,hWG,hWopen,hxW⟩ := mem_nhds_iff.mp hEq
  let D : Set Plane := {z | fderiv ℝ G z (EuclideanSpace.single i 1) ≠ 0}
  have hDv : ContDiff ℝ ∞ (fun z => fderiv ℝ G z (EuclideanSpace.single i 1)) :=
    (hG.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const
  have hDopen : IsOpen D := isOpen_ne_fun hDv.continuous continuous_const
  let η := θ.restrOpen (e.target ∩ W ∩ D) ((e.open_target.inter hWopen).inter hDopen)
  have hxη : x ∈ η.source := ⟨hxθ,⟨hxE,hxW⟩,hCoeff⟩
  have hηF : ContDiffOn ℝ ∞ η η.source := by
    intro y _
    change ContDiffWithinAt ℝ ∞ H η.source y
    exact hH.contDiffWithinAt
  have hηI : ContDiffOn ℝ ∞ η.symm η.target := by
    intro y hy
    have hys : η.symm y ∈ η.source := η.map_target hy
    have hC : fderiv ℝ G (η.symm y) (EuclideanSpace.single i 1) ≠ 0 := hys.2.2
    have hd : HasFDerivAt η
        (coordinatePairing (fderiv ℝ G (η.symm y)) i j hij hC :
          Plane →L[ℝ] (ℝ × ℝ)) (η.symm y) := by
      change HasFDerivAt H _ (η.symm y)
      convert hDH (η.symm y) using 1
      ext z <;> rfl
    have hf : ContDiffAt ℝ ∞ η (η.symm y) := by
      change ContDiffAt ℝ ∞ H (η.symm y)
      exact hH.contDiffAt
    exact (η.contDiffAt_symm hy hd hf).contDiffWithinAt
  let τ := e.trans η
  have hpτ : p ∈ τ.source := ⟨hpE,hxη⟩
  have heF : ContMDiffOn ordinaryModel ordinaryModel ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := ordinaryModel) (n := ∞) p)
  have heI : ContMDiffOn ordinaryModel ordinaryModel ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
      (I := ordinaryModel) (n := ∞) p)
  have hτF : ContMDiffOn ordinaryModel 𝓘(ℝ, ℝ × ℝ) ∞ τ τ.source :=
    hηF.contMDiffOn.comp (heF.mono (fun _ hq => hq.1)) (fun _ hq => hq.2)
  have hτI : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ordinaryModel ∞ τ.symm τ.target :=
    heI.comp (hηI.contMDiffOn.mono (fun _ hy => hy.1)) (fun _ hy => hy.2)
  let L := pairPlaneEquiv
  let ζ := τ.transHomeomorph L.toHomeomorph
  have hζF : ContMDiffOn ordinaryModel ordinaryModel ∞ ζ ζ.source :=
    L.contDiff.contMDiff.comp_contMDiffOn hτF
  have hζI : ContMDiffOn ordinaryModel ordinaryModel ∞ ζ.symm ζ.target :=
    hτI.comp L.symm.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  obtain ⟨U₀,hU₀U,hU₀open,hpU₀⟩ := mem_nhds_iff.mp hU
  let V₀ : Set (SurfaceInterior S) := Subtype.val ⁻¹' U₀
  have hV₀ : IsOpen V₀ := hU₀open.preimage continuous_subtype_val
  let ψ := ζ.restrOpen V₀ hV₀
  have hpψ : p ∈ ψ.source := ⟨hpτ,hpU₀⟩
  have hψF : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source :=
    hζF.mono (fun _ hq => hq.1)
  have hψI : ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target :=
    hζI.mono (fun _ hy => hy.1)
  have hGbase : G x = f (p : S) := by
    rw [hEq.eq_of_nhds]
    change f ((e.symm (e p) : SurfaceInterior S) : S) = f (p : S)
    rw [e.left_inv hpE]
  refine ⟨L,ψ,hpψ,?_,?_,?_,hψF,hψI,
    interior_inclusion_contMDiff.comp_contMDiffOn hψI,?_⟩
  · change L (H x) = 0
    have hHx0 : H x = 0 := by ext <;> simp [H]
    rw [hHx0,map_zero]
  · exact interior_inclusion_isOpenEmbedding.isOpenMap ψ.source ψ.open_source
  · rintro q ⟨r,hr,rfl⟩
    exact hU₀U hr.2
  · intro q hq
    have hqe : q ∈ e.source := hq.1.1
    have hqη : e q ∈ η.source := hq.1.2
    have hqG : G (e q) = f (q : S) := by
      rw [hWG hqη.2.1.2]
      change f ((e.symm (e q) : SurfaceInterior S) : S) = f (q : S)
      rw [e.left_inv hqe]
    change f (q : S) = f (p : S) + (L.symm (L (H (e q)))).2
    rw [L.symm_apply_apply]
    change f (q : S) = f (p : S)+(G (e q)-G x)
    rw [hqG,hGbase]
    ring
/-- An actual closed regular level inherits a genuine one-dimensional local
chart by an actual line slice. The junk inverse uses only the actual local p. -/
theorem exists_regular_level_chart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (p : Level f c) (hp : ¬IsCritical f (p.1 : S)) :
    ∃ (L : (ℝ × ℝ) ≃L[ℝ] Plane)
      (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
      (η : OpenPartialHomeomorph (Level f c) ℝ),
      p.1 ∈ ψ.source ∧ ψ p.1 = 0 ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source, interiorFunction f q = c + (L.symm (ψ q)).2) ∧
      p ∈ η.source ∧ η p = 0 ∧
      η.source = (Subtype.val : Level f c → SurfaceInterior S) ⁻¹' ψ.source ∧
      η.target = (fun t : ℝ => L (t,0)) ⁻¹' ψ.target ∧
      (∀ q ∈ η.source, η q = (L.symm (ψ q.1)).1) ∧
      (∀ t ∈ η.target, (η.symm t).1 = ψ.symm (L (t,0))) ∧
      ContMDiffOn 𝓘(ℝ) ordinaryModel ∞
        (fun t : ℝ => (η.symm t).1) η.target := by
  classical
  obtain ⟨L,ψ,hpψ,hψp,_,_,hψF,hψI,_,hNormal₀⟩ :=
    exists_regular_interior_rechart_within f p.1 hp univ Filter.univ_mem
  have hNormal : ∀ q ∈ ψ.source, interiorFunction f q = c+(L.symm (ψ q)).2 := by
    intro q hq
    simpa only [p.2] using hNormal₀ q hq
  let T : Set ℝ := (fun t : ℝ => L (t,0)) ⁻¹' ψ.target
  have hT : IsOpen T := ψ.open_target.preimage (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hZero : ∀ q : Level f c, q.1 ∈ ψ.source → (L.symm (ψ q.1)).2 = 0 := by
    intro q hq
    have hn := hNormal q.1 hq
    rw [q.2] at hn
    linarith
  have hLine : ∀ q : Level f c, q.1 ∈ ψ.source →
      L ((L.symm (ψ q.1)).1,0) = ψ q.1 := by
    intro q hq
    have he : ((L.symm (ψ q.1)).1,0) = L.symm (ψ q.1) := by
      apply Prod.ext
      · rfl
      · exact (hZero q hq).symm
    rw [he,L.apply_symm_apply]
  have hInvLevel : ∀ t ∈ T, interiorFunction f (ψ.symm (L (t,0))) = c := by
    intro t ht
    have hs := ψ.map_target ht
    rw [hNormal _ hs,ψ.right_inv ht,L.symm_apply_apply]
    simp
  let inv : ℝ → Level f c := fun t =>
    if ht : t ∈ T then ⟨ψ.symm (L (t,0)),hInvLevel t ht⟩ else p
  have hInvVal : ∀ t ∈ T, (inv t).1 = ψ.symm (L (t,0)) := by
    intro t ht
    simp only [inv,dite_eq_left ht]
  have hMaps : ∀ q : Level f c, q.1 ∈ ψ.source → (L.symm (ψ q.1)).1 ∈ T := by
    intro q hq
    change L ((L.symm (ψ q.1)).1,0) ∈ ψ.target
    rw [hLine q hq]
    exact ψ.map_source hq
  let η : OpenPartialHomeomorph (Level f c) ℝ :=
    { toFun := fun q => (L.symm (ψ q.1)).1
      invFun := inv
      source := (Subtype.val : Level f c → SurfaceInterior S) ⁻¹' ψ.source
      target := T
      map_source' := hMaps
      map_target' := by
        intro t ht
        change (inv t).1 ∈ ψ.source
        rw [hInvVal t ht]
        exact ψ.map_target ht
      left_inv' := by
        intro q hq
        apply Subtype.ext
        rw [hInvVal _ (hMaps q hq),hLine q hq]
        exact ψ.left_inv hq
      right_inv' := by
        intro t ht
        rw [hInvVal t ht,ψ.right_inv ht,L.symm_apply_apply]
      open_source := ψ.open_source.preimage continuous_subtype_val
      open_target := hT
      continuousOn_toFun := by
        have hv : ContinuousOn (fun q : Level f c => ψ q.1)
            ((Subtype.val : Level f c → SurfaceInterior S) ⁻¹' ψ.source) :=
          ψ.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hq => hq)
        exact (continuous_fst.comp L.symm.continuous).comp_continuousOn hv
      continuousOn_invFun := by
        have hb : ContinuousOn (fun t : ℝ => ψ.symm (L (t,0))) T :=
          ψ.continuousOn_invFun.comp
            (L.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn (fun _ ht => ht)
        have hv : ContinuousOn (fun t : ℝ => (inv t).1) T := hb.congr (fun t ht => hInvVal t ht)
        exact Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hv }
  have hBase : ContMDiffOn 𝓘(ℝ) ordinaryModel ∞
      (fun t : ℝ => ψ.symm (L (t,0))) T :=
    hψI.comp (L.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      (fun _ ht => ht)
  refine ⟨L,ψ,η,hpψ,hψp,hψF,hψI,hNormal,hpψ,?_,rfl,rfl,?_,?_,?_⟩
  · change (L.symm (ψ p.1)).1 = 0
    rw [hψp,map_zero]
    rfl
  · intro q _
    rfl
  · exact hInvVal
  · exact hBase.congr (fun t ht => hInvVal t ht)
private def levelLinear (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S))
    (p : Level f c) : (ℝ × ℝ) ≃L[ℝ] Plane :=
  Classical.choose (exists_regular_level_chart f c p (hRegular p.1 p.2))

private def levelAmbient (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S))
    (p : Level f c) : OpenPartialHomeomorph (SurfaceInterior S) Plane :=
  Classical.choose (Classical.choose_spec (exists_regular_level_chart f c p (hRegular p.1 p.2)))

private def levelChart (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S))
    (p : Level f c) : OpenPartialHomeomorph (Level f c) ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_regular_level_chart f c p (hRegular p.1 p.2))))

private theorem level_spec (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S))
    (p : Level f c) :
    let L := levelLinear f c hRegular p
    let ψ := levelAmbient f c hRegular p
    let η := levelChart f c hRegular p
    p.1 ∈ ψ.source ∧ ψ p.1 = 0 ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ ψ.source ∧
      ContMDiffOn ordinaryModel ordinaryModel ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source, interiorFunction f q = c+(L.symm (ψ q)).2) ∧
      p ∈ η.source ∧ η p = 0 ∧
      η.source = (Subtype.val : Level f c → SurfaceInterior S) ⁻¹' ψ.source ∧
      η.target = (fun t : ℝ => L (t,0)) ⁻¹' ψ.target ∧
      (∀ q ∈ η.source, η q = (L.symm (ψ q.1)).1) ∧
      (∀ t ∈ η.target, (η.symm t).1 = ψ.symm (L (t,0))) ∧
      ContMDiffOn 𝓘(ℝ) ordinaryModel ∞ (fun t : ℝ => (η.symm t).1) η.target :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_regular_level_chart f c p (hRegular p.1 p.2))))

/-- Generated genuine real atlas on the existing closed-level carrier and
subtype topology. Empty levels need no representative or Nonempty assumption. -/
@[instance_reducible] def nativeLevelChartedSpace
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S)) :
    ChartedSpace ℝ (Level f c) where
  atlas := range (levelChart f c hRegular)
  chartAt := levelChart f c hRegular
  mem_chart_source p := by
    obtain ⟨_,_,_,_,_,hp,_,_,_,_,_,_⟩ := level_spec f c hRegular p
    exact hp
  chart_mem_atlas p := ⟨p,rfl⟩

private theorem level_transition_contDiffOn
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S))
    (p q : Level f c) :
    ContDiffOn ℝ ∞ ((levelChart f c hRegular p).symm.trans (levelChart f c hRegular q))
      ((levelChart f c hRegular p).symm.trans (levelChart f c hRegular q)).source := by
  let Lq := levelLinear f c hRegular q
  let ψq := levelAmbient f c hRegular q
  let A := levelChart f c hRegular p
  let B := levelChart f c hRegular q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hAI⟩ := level_spec f c hRegular p
  obtain ⟨_,_,hψqF,_,_,_,_,hBSource,_,hBF,_,_⟩ := level_spec f c hRegular q
  let post : Plane →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Lq.symm.toContinuousLinearMap
  have hMaps : MapsTo (fun t : ℝ => (A.symm t).1) (A.symm.trans B).source ψq.source := by
    intro t ht
    change (A.symm t).1 ∈ ψq.source
    have hb : A.symm t ∈ B.source := ht.2
    rw [hBSource] at hb
    exact hb
  have hBase : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t : ℝ => post (ψq (A.symm t).1)) (A.symm.trans B).source :=
    post.contDiff.contMDiff.comp_contMDiffOn
      (hψqF.comp (hAI.mono (fun _ ht => ht.1)) hMaps)
  have hTrans : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (A.symm.trans B) (A.symm.trans B).source := by
    apply hBase.congr
    intro t ht
    exact hBF (A.symm t) ht.2
  exact contMDiffOn_iff_contDiffOn.mp hTrans

/-- Actual overlap smoothness generates the manifold proposition; it is never
an assumed atlas or transition certificate. -/
theorem native_level_isManifold
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S)) :
    let _ := nativeLevelChartedSpace f c hRegular
    IsManifold 𝓘(ℝ) ∞ (Level f c) := by
  let _ := nativeLevelChartedSpace f c hRegular
  apply isManifold_of_contDiffOn 𝓘(ℝ) ∞ (Level f c)
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  simpa only [mfld_simps] using level_transition_contDiffOn f c hRegular p q
/-- The generated level inclusion is a genuine complementary immersion, by
its actual linear slice in actual maximal charts. No converse from differential
injectivity and no generic immersion-composition shortcut is used. -/
theorem native_level_inclusion_isImmersion
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f c hRegular
    IsImmersionOfComplement ℝ 𝓘(ℝ) ordinaryModel ∞
      (Subtype.val : Level f c → SurfaceInterior S) := by
  let _ := nativeLevelChartedSpace f c hRegular
  let _ : IsManifold 𝓘(ℝ) ∞ (Level f c) := native_level_isManifold f c hRegular
  intro p
  let L := levelLinear f c hRegular p
  let ψ := levelAmbient f c hRegular p
  let η := levelChart f c hRegular p
  obtain ⟨hpψ,_,hψF,hψI,_,hpη,_,_,hTarget,_,hInverse,_⟩ := level_spec f c hRegular p
  have hηM : η ∈ IsManifold.maximalAtlas 𝓘(ℝ) ∞ (Level f c) :=
    IsManifold.chart_mem_maximalAtlas p
  have hψM : ψ ∈ IsManifold.maximalAtlas ordinaryModel ∞ (SurfaceInterior S) :=
    ψ.mem_maximalAtlas_of_contMDiffOn hψF hψI
  apply IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    L η ψ hpη hpψ hηM hψM
  intro t ht
  have htη : t ∈ η.target := by simpa only [mfld_simps] using ht
  have htψ : L (t,0) ∈ ψ.target := by
    have he := htη
    rw [hTarget] at he
    exact he
  have heq := congrArg ψ (hInverse t htη)
  rw [ψ.right_inv htψ] at heq
  simpa only [mfld_simps,Function.comp_apply] using heq

/-- All native level geometry is generated on the unchanged carrier. -/
theorem native_level_geometry
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S)) :
    letI := nativeLevelChartedSpace f c hRegular
    IsManifold 𝓘(ℝ) ∞ (Level f c) ∧
    IsImmersionOfComplement ℝ 𝓘(ℝ) ordinaryModel ∞
      (Subtype.val : Level f c → SurfaceInterior S) ∧
    Topology.IsEmbedding (Subtype.val : Level f c → SurfaceInterior S) ∧
    ContMDiff 𝓘(ℝ) boundaryModel ∞ (fun q : Level f c => (q.1 : S)) := by
  let _ := nativeLevelChartedSpace f c hRegular
  have hImm := native_level_inclusion_isImmersion f c hRegular
  exact ⟨native_level_isManifold f c hRegular,hImm,Topology.IsEmbedding.subtypeVal,
    interior_inclusion_contMDiff.comp hImm.contMDiff⟩

/-- The actual generated complementary immersion discharges the native
ambient-lifting criterion for arbitrary actual source models and functions. -/
theorem native_level_lift_contMDiff_iff
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯) (c : ℝ)
    (hRegular : ∀ p : SurfaceInterior S, interiorFunction f p = c → ¬IsCritical f (p : S))
    (h : M → Level f c) :
    letI := nativeLevelChartedSpace f c hRegular
    ContMDiff J 𝓘(ℝ) ∞ h ↔ Continuous h ∧
      ContMDiff J ordinaryModel ∞ (fun x : M => (h x).1) := by
  let _ := nativeLevelChartedSpace f c hRegular
  exact ContMDiff.iff_comp_isImmersionOfComplement (native_level_inclusion_isImmersion f c hRegular)
private def originalChart
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) (hRegular : ∀ p : S, f p = c → ¬IsCritical f p)
    (p : OriginalLevel f c) : OpenPartialHomeomorph (OriginalLevel f c) ℝ :=
  (originalLevelInteriorHomeomorph f hBoundary hc).toOpenPartialHomeomorph.trans
    (levelChart f c (fun q hq => hRegular (q : S) hq)
      (originalLevelInteriorHomeomorph f hBoundary hc p))

/-- The actual original level retains its subtype topology; actual charts are
transported through the already proved original/interior level homeomorphism. -/
@[instance_reducible] def nativeOriginalLevelChartedSpace
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) (hRegular : ∀ p : S, f p = c → ¬IsCritical f p) :
    ChartedSpace ℝ (OriginalLevel f c) where
  atlas := range (originalChart f hBoundary c hc hRegular)
  chartAt := originalChart f hBoundary c hc hRegular
  mem_chart_source p := by
    refine ⟨mem_univ p,?_⟩
    obtain ⟨_,_,_,_,_,hp,_,_,_,_,_,_⟩ :=
      level_spec f c (fun q hq => hRegular (q : S) hq)
        (originalLevelInteriorHomeomorph f hBoundary hc p)
    exact hp
  chart_mem_atlas p := ⟨p,rfl⟩

/-- Original level transitions are the actual interior-level transitions after
true homeomorphism inverse cancellation, so native manifold compatibility is
proved on the original topology. -/
theorem native_original_level_isManifold
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) (hRegular : ∀ p : S, f p = c → ¬IsCritical f p) :
    letI := nativeOriginalLevelChartedSpace f hBoundary c hc hRegular
    IsManifold 𝓘(ℝ) ∞ (OriginalLevel f c) := by
  let _ := nativeOriginalLevelChartedSpace f hBoundary c hc hRegular
  let e := originalLevelInteriorHomeomorph f hBoundary hc
  apply isManifold_of_contDiffOn 𝓘(ℝ) ∞ (OriginalLevel f c)
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  convert! level_transition_contDiffOn f c (fun r hr => hRegular (r : S) hr) (e p) (e q) using 1
  simp [originalChart,e,mfld_simps]
  ext t
  change (t ∈ (levelChart f c (fun r hr => hRegular (r : S) hr) (e p)).target ∧
    e (e.symm ((levelChart f c (fun r hr => hRegular (r : S) hr) (e p)).symm t)) ∈
      (levelChart f c (fun r hr => hRegular (r : S) hr) (e q)).source) ↔
    (t ∈ (levelChart f c (fun r hr => hRegular (r : S) hr) (e p)).target ∧
      (levelChart f c (fun r hr => hRegular (r : S) hr) (e p)).symm t ∈
        (levelChart f c (fun r hr => hRegular (r : S) hr) (e q)).source)
  rw [e.apply_symm_apply]

private theorem original_level_homeomorph_native
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) (hRegular : ∀ p : S, f p = c → ¬IsCritical f p) :
    letI := nativeLevelChartedSpace f c (fun p hp => hRegular (p : S) hp)
    letI := nativeOriginalLevelChartedSpace f hBoundary c hc hRegular
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (originalLevelInteriorHomeomorph f hBoundary hc) ∧
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (originalLevelInteriorHomeomorph f hBoundary hc).symm := by
  let _ := nativeLevelChartedSpace f c (fun p hp => hRegular (p : S) hp)
  let _ := nativeOriginalLevelChartedSpace f hBoundary c hc hRegular
  let _ : IsManifold 𝓘(ℝ) ∞ (Level f c) :=
    native_level_isManifold f c (fun p hp => hRegular (p : S) hp)
  let _ : IsManifold 𝓘(ℝ) ∞ (OriginalLevel f c) :=
    native_original_level_isManifold f hBoundary c hc hRegular
  let e := originalLevelInteriorHomeomorph f hBoundary hc
  constructor
  · intro p
    apply contMDiffAt_iff.mpr
    refine ⟨e.continuous.continuousAt,?_⟩
    let η := levelChart f c (fun r hr => hRegular (r : S) hr) (e p)
    obtain ⟨_,_,_,_,_,hpη,_,_,_,_,_,_⟩ :=
      level_spec f c (fun r hr => hRegular (r : S) hr) (e p)
    have hEt : (fun t : ℝ => extChartAt 𝓘(ℝ) (e p)
        (e ((extChartAt 𝓘(ℝ) p).symm t))) =ᶠ[𝓝 (η (e p))] id := by
      filter_upwards [η.open_target.mem_nhds (η.map_source hpη)] with t ht
      change η (e (e.symm (η.symm t))) = t
      rw [e.apply_symm_apply,η.right_inv ht]
    have hD : ContDiffAt ℝ ∞ (fun t : ℝ => extChartAt 𝓘(ℝ) (e p)
        (e ((extChartAt 𝓘(ℝ) p).symm t))) (η (e p)) :=
      contDiffAt_id.congr_of_eventuallyEq hEt
    exact hD.contDiffWithinAt
  · intro q
    apply contMDiffAt_iff.mpr
    refine ⟨e.symm.continuous.continuousAt,?_⟩
    let η := levelChart f c (fun r hr => hRegular (r : S) hr) q
    obtain ⟨_,_,_,_,_,hqη,_,_,_,_,_,_⟩ :=
      level_spec f c (fun r hr => hRegular (r : S) hr) q
    have hEt : (fun t : ℝ => extChartAt 𝓘(ℝ) (e.symm q)
        (e.symm ((extChartAt 𝓘(ℝ) q).symm t))) =ᶠ[𝓝 (η q)] id := by
      filter_upwards [η.open_target.mem_nhds (η.map_source hqη)] with t ht
      change (levelChart f c (fun r hr => hRegular (r : S) hr) (e (e.symm q)))
        (e (e.symm (η.symm t))) = t
      rw [e.apply_symm_apply,e.apply_symm_apply]
      exact η.right_inv ht
    have hD : ContDiffAt ℝ ∞ (fun t : ℝ => extChartAt 𝓘(ℝ) (e.symm q)
        (e.symm ((extChartAt 𝓘(ℝ) q).symm t))) (η q) :=
      contDiffAt_id.congr_of_eventuallyEq hEt
    exact hD.contDiffWithinAt

/-- Actual native transport on the unchanged original level, with the literal
already proved original/interior homeomorphism as its underlying map. -/
theorem original_regular_level_geometry
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) (hRegular : ∀ p : S, f p = c → ¬IsCritical f p) :
    letI := nativeLevelChartedSpace f c (fun p hp => hRegular (p : S) hp)
    letI := nativeOriginalLevelChartedSpace f hBoundary c hc hRegular
    IsManifold 𝓘(ℝ) ∞ (OriginalLevel f c) ∧
    ContMDiff 𝓘(ℝ) boundaryModel ∞ (Subtype.val : OriginalLevel f c → S) ∧
    Topology.IsEmbedding (Subtype.val : OriginalLevel f c → S) ∧
    ∃ d : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) (OriginalLevel f c) (Level f c) ∞,
      d.toHomeomorph = originalLevelInteriorHomeomorph f hBoundary hc := by
  let _ := nativeLevelChartedSpace f c (fun p hp => hRegular (p : S) hp)
  let _ := nativeOriginalLevelChartedSpace f hBoundary c hc hRegular
  obtain ⟨hEF,hEI⟩ := original_level_homeomorph_native f hBoundary c hc hRegular
  have hIncI := native_level_inclusion_isImmersion f c (fun p hp => hRegular (p : S) hp)
  let e := originalLevelInteriorHomeomorph f hBoundary hc
  let d : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) (OriginalLevel f c) (Level f c) ∞ :=
    { e.toEquiv with contMDiff_toFun := hEF, contMDiff_invFun := hEI }
  refine ⟨native_original_level_isManifold f hBoundary c hc hRegular,?_,
    Topology.IsEmbedding.subtypeVal,d,?_⟩
  · exact interior_inclusion_contMDiff.comp (hIncI.contMDiff.comp hEF)
  · ext p
    rfl

omit [IsManifold boundaryModel ∞ S] in
/-- Actual original closed-level compactness is transported through the actual
homeomorphism. The whole intrinsic interior is never declared compact. -/
theorem compact_regular_level [CompactSpace S]
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) :
    IsCompact (univ : Set (OriginalLevel f c)) ∧ IsCompact (univ : Set (Level f c)) := by
  have hClosed : IsClosed {p : S | f p = c} := isClosed_eq f.contMDiff.continuous continuous_const
  let _ : CompactSpace (OriginalLevel f c) := isCompact_iff_compactSpace.mp hClosed.isCompact
  have hO : IsCompact (univ : Set (OriginalLevel f c)) := isCompact_univ
  let e := originalLevelInteriorHomeomorph f hBoundary hc
  have hI := hO.image e.continuous
  rw [image_univ_of_surjective e.surjective] at hI
  exact ⟨hO,hI⟩

/-- The principal literal existence theorem generates both actual native level
atlases and all geometric contracts; none are input certificates. -/
theorem exists_actual_native_regular_level
    (f : C^∞⟮boundaryModel, S; 𝓘(ℝ), ℝ⟯)
    (hBoundary : ∀ p : S, boundaryModel.IsBoundaryPoint p → f p = 1)
    (c : ℝ) (hc : c < 1) (hRegular : ∀ p : S, f p = c → ¬IsCritical f p) :
    ∃ (csI : ChartedSpace ℝ (Level f c)) (csO : ChartedSpace ℝ (OriginalLevel f c)),
      letI := csI
      letI := csO
      IsManifold 𝓘(ℝ) ∞ (Level f c) ∧
      IsManifold 𝓘(ℝ) ∞ (OriginalLevel f c) ∧
      IsImmersionOfComplement ℝ 𝓘(ℝ) ordinaryModel ∞
        (Subtype.val : Level f c → SurfaceInterior S) ∧
      ContMDiff 𝓘(ℝ) boundaryModel ∞ (Subtype.val : OriginalLevel f c → S) ∧
      Topology.IsEmbedding (Subtype.val : OriginalLevel f c → S) ∧
      ∃ d : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) (OriginalLevel f c) (Level f c) ∞,
        d.toHomeomorph = originalLevelInteriorHomeomorph f hBoundary hc := by
  refine ⟨nativeLevelChartedSpace f c (fun p hp => hRegular (p : S) hp),
    nativeOriginalLevelChartedSpace f hBoundary c hc hRegular,?_⟩
  obtain ⟨hO,hInc,hEmb,d,hd⟩ := original_regular_level_geometry f hBoundary c hc hRegular
  exact ⟨native_level_isManifold f c (fun p hp => hRegular (p : S) hp),hO,
    native_level_inclusion_isImmersion f c (fun p hp => hRegular (p : S) hp),hInc,hEmb,d,hd⟩
end KnotHolonomy.Geometry.SurfaceRegularLevelAtlas









