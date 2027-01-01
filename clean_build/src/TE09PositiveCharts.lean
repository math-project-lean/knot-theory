import TE09TangentCharts
import TE09Reflection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]

namespace SmoothBaseChart
variable (a : SmoothBaseChart M)

def restrict (U : Set M) (hU : IsOpen U) : SmoothBaseChart M :=
  ⟨a.1.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ 𝓘(ℝ, Plane)) a.2 hU⟩

@[simp] theorem restrict_source (U : Set M) (hU : IsOpen U) :
    (a.restrict U hU).1.source = a.1.source ∩ U := a.1.restr_source' U hU

@[simp] theorem restrict_coe (U : Set M) (hU : IsOpen U) :
    ((a.restrict U hU).1 : M → Plane) = a.1 := rfl

@[simp] theorem restrict_coe_symm (U : Set M) (hU : IsOpen U) :
    ((a.restrict U hU).1.symm : Plane → M) = a.1.symm := rfl

def postcompose (L : Plane ≃L[ℝ] Plane) : SmoothBaseChart M := by
  let e := a.1.trans L.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e, e.mem_maximalAtlas_of_contMDiffOn ?_ ?_⟩
  · exact L.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas a.2).mono (by
        intro y hy
        exact hy.1))
  · exact (contMDiffOn_symm_of_mem_maximalAtlas a.2).comp
      L.symm.toContinuousLinearMap.contMDiff.contMDiffOn (fun _ hu => hu.2)

@[simp] theorem postcompose_source (L : Plane ≃L[ℝ] Plane) :
    (a.postcompose L).1.source = a.1.source := by
  simp [postcompose, OpenPartialHomeomorph.trans_source]

@[simp] theorem postcompose_coe (L : Plane ≃L[ℝ] Plane) :
    ((a.postcompose L).1 : M → Plane) = L ∘ a.1 := rfl

@[simp] theorem postcompose_coe_symm (L : Plane ≃L[ℝ] Plane) :
    ((a.postcompose L).1.symm : Plane → M) = a.1.symm ∘ L.symm := rfl

/-- The given orientation evaluated on the genuine inverse-chart tangent basis. -/
def volume (O : SmoothOrientation (n := 2) M) (y : M) : ℝ :=
  O.topForm y (fun i => (a.tangentFrame y).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))

theorem restrict_volume (O : SmoothOrientation (n := 2) M)
    (U : Set M) (hU : IsOpen U) {y : M} (hy : y ∈ (a.restrict U hU).1.source) :
    (a.restrict U hU).volume O y = a.volume O y := by
  have hya : y ∈ a.1.source := (a.restrict_source U hU ▸ hy).1
  unfold volume
  congr 1
  funext i
  change ((a.restrict U hU).tangentFrame y).symm.toContinuousLinearMap _ =
    (a.tangentFrame y).symm.toContinuousLinearMap _
  rw [(a.restrict U hU).tangentFrame_symm_eq hy, a.tangentFrame_symm_eq hya]
  rfl

theorem postcompose_tangentFrame (L : Plane ≃L[ℝ] Plane) {y : M}
    (hy : y ∈ a.1.source) :
    (a.postcompose L).tangentFrame y = (a.tangentFrame y).trans L := by
  apply ContinuousLinearEquiv.ext
  funext v
  change ((a.postcompose L).tangentFrame y).toContinuousLinearMap v =
    L.toContinuousLinearMap ((a.tangentFrame y).toContinuousLinearMap v)
  rw [(a.postcompose L).tangentFrame_eq (by simpa using hy), a.tangentFrame_eq hy]
  have hc := mfderiv_comp (f := (a.1 : M → Plane)) (g := (L : Plane → Plane)) (x := y)
    L.toContinuousLinearMap.mdifferentiableAt
    (mdifferentiableAt_of_mem_maximalAtlas a.smooth_one hy)
  rw [mfderiv_eq_fderiv] at hc
  have hL : fderiv ℝ L (a.1 y) = L.toContinuousLinearMap := L.toContinuousLinearMap.fderiv
  simp only [hL] at hc
  convert! congrArg (fun f => f v) hc using 1

def volumeForm (O : SmoothOrientation (n := 2) M) (y : M) :
    ContinuousAlternatingMap ℝ Plane ℝ (Fin 2) :=
  (O.topForm y).compContinuousLinearMap (a.tangentFrame y).symm.toContinuousLinearMap

theorem volume_ne_zero (O : SmoothOrientation (n := 2) M) (y : M) :
    a.volume O y ≠ 0 := by
  apply P018.TE09.plane_topform_basis_ne_zero (a.volumeForm O y)
  intro hz
  apply O.nonvanishing y
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg (fun f : ContinuousAlternatingMap ℝ Plane ℝ (Fin 2) =>
    f (fun i => a.tangentFrame y (v i))) hz
  simpa [volumeForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def] using h

theorem volume_change (b : SmoothBaseChart M) (O : SmoothOrientation (n := 2) M) (y : M) :
    a.volume O y =
      (b.tangentChart.change a.tangentChart y : Plane →L[ℝ] Plane).det * b.volume O y := by
  have h := P018.TE09.plane_topform_linear_change (b.volumeForm O y)
    (b.tangentChart.change a.tangentChart y)
  simpa [volumeForm, volume, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    BundleChart.change_apply, tangentChart, Function.comp_def] using h

theorem reflection_volume (O : SmoothOrientation (n := 2) M) {y : M}
    (hy : y ∈ a.1.source) :
    (a.postcompose P018.TE09.planeReflection).volume O y = -a.volume O y := by
  unfold volume
  rw [a.postcompose_tangentFrame P018.TE09.planeReflection hy]
  have h := P018.TE09.plane_topform_reflection (a.volumeForm O y)
  simpa [volumeForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.symm_trans_apply, P018.TE09.planeReflection_symm,
    Function.comp_def] using h

def canonical (p : M) : SmoothBaseChart M :=
  ⟨chartAt Plane p, chart_mem_maximalAtlas p⟩

theorem canonical_volume (p : M) (O : SmoothOrientation (n := 2) M) {u : Plane}
    (hu : u ∈ (canonical p).1.target) :
    (canonical p).volume O ((canonical p).1.symm u) =
      O.topForm ((extChartAt 𝓘(ℝ, Plane) p).symm u) (chartFrame p u) := by
  unfold volume chartFrame
  congr 1
  funext i
  change ((canonical p).tangentFrame ((canonical p).1.symm u)).symm.toContinuousLinearMap _ = _
  rw [(canonical p).tangentFrame_symm_eq ((canonical p).1.map_target hu),
    (canonical p).1.right_inv hu]
  simp only [canonical, mfld_simps]
  rfl

theorem canonical_volume_continuous (p : M) (O : SmoothOrientation (n := 2) M) :
    ContinuousOn ((canonical p).volume O) (canonical p).1.source := by
  have ht : ContinuousOn
      (fun u => (canonical p).volume O ((canonical p).1.symm u)) (canonical p).1.target := by
    have hs : ContinuousOn
        (fun u => O.topForm ((extChartAt 𝓘(ℝ, Plane) p).symm u) (chartFrame p u))
        (canonical p).1.target := by
      simpa only [canonical, mfld_simps] using (O.coefficients_smooth p).continuousOn
    apply hs.congr
    intro u hu
    exact canonical_volume p O hu
  refine (ht.comp (canonical p).1.continuousOn (canonical p).1.mapsTo).congr ?_
  intro y hy
  simp only [Function.comp_apply, (canonical p).1.left_inv hy]

theorem exists_positive (O : SmoothOrientation (n := 2) M) (p : M) :
    ∃ a : SmoothBaseChart M, p ∈ a.1.source ∧ ∀ y ∈ a.1.source, 0 < a.volume O y := by
  let a := canonical p
  have hp : p ∈ a.1.source := mem_chart_source Plane p
  have hc : ContinuousOn (a.volume O) a.1.source := canonical_volume_continuous p O
  rcases lt_or_gt_of_ne (a.volume_ne_zero O p) with hn | hpos
  · let U := a.1.source ∩ a.volume O ⁻¹' Iio 0
    have hU : IsOpen U := hc.isOpen_inter_preimage a.1.open_source isOpen_Iio
    let b := a.restrict U hU
    have hpb : p ∈ b.1.source := by
      rw [restrict_source]
      exact ⟨hp, hp, hn⟩
    refine ⟨b.postcompose P018.TE09.planeReflection, by simpa using hpb, ?_⟩
    intro y hy
    have hyb : y ∈ b.1.source := by simpa using hy
    have hyU : y ∈ U := (a.restrict_source U hU ▸ hyb).2
    rw [b.reflection_volume O hyb, a.restrict_volume O U hU hyb]
    exact neg_pos.mpr hyU.2
  · let U := a.1.source ∩ a.volume O ⁻¹' Ioi 0
    have hU : IsOpen U := hc.isOpen_inter_preimage a.1.open_source isOpen_Ioi
    let b := a.restrict U hU
    have hpb : p ∈ b.1.source := by
      rw [restrict_source]
      exact ⟨hp, hp, hpos⟩
    refine ⟨b, hpb, ?_⟩
    intro y hy
    have hyU : y ∈ U := (a.restrict_source U hU ▸ hy).2
    rw [a.restrict_volume O U hU hy]
    exact hyU.2

theorem positive_change (b : SmoothBaseChart M) (O : SmoothOrientation (n := 2) M)
    (ha : ∀y∈a.1.source, 0 < a.volume O y)
    (hb : ∀y∈b.1.source, 0 < b.volume O y)
    {u : Plane} (hu : u ∈ a.overlap b) :
    0 < (fderiv ℝ (b.1 ∘ a.1.symm) u).det := by
  have hya := a.1.map_target hu.1
  have hyb := hu.2
  have hv := a.volume_change b O (a.1.symm u)
  rw [b.tangent_change_eq a hyb hya, a.1.right_inv hu.1] at hv
  have hmul : 0 < (fderiv ℝ (b.1 ∘ a.1.symm) u).det * b.volume O (a.1.symm u) := by
    rw [← hv]
    exact ha _ hya
  exact (mul_pos_iff_of_pos_right (hb _ hyb)).mp hmul

end SmoothBaseChart

/-- Every chart of this atlas is positively calibrated by the supplied actual top form. -/
def positiveBaseAtlas (O : SmoothOrientation (n := 2) M) : PositiveBaseAtlas M where
  Index := {a : SmoothBaseChart M // ∀y∈a.1.source, 0 < a.volume O y}
  chart i := i.1
  cover := by
    intro p _
    obtain ⟨a, hp, ha⟩ := SmoothBaseChart.exists_positive O p
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hp⟩
  change_positive i j _ hu := i.1.positive_change j.1 O i.2 j.2 hu

theorem positiveBaseAtlas_calibrated (O : SmoothOrientation (n := 2) M)
    (i : (positiveBaseAtlas O).Index) (y : M)
    (hy : y ∈ ((positiveBaseAtlas O).chart i).1.source) :
    0 < ((positiveBaseAtlas O).chart i).volume O y := i.2 y hy

/-- The actual tangent bundle atlas constructed from the given original smooth orientation. -/
def orientedTangentAtlas (O : SmoothOrientation (n := 2) M) :
    OrientedBundleAtlas (TangentSpace 𝓘(ℝ, Plane) : M → Type _) :=
  (positiveBaseAtlas O).tangentAtlas

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
