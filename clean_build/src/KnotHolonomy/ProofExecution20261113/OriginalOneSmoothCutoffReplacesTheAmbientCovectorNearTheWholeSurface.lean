import KnotHolonomy.FullContracts20261013.ASDGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface

-- The complement of O is included in the zero neighborhood. A pointwise
-- zero condition on the complement would give no control of the support
-- at the boundary, where the formula involving P need not be smooth.
private theorem surface_plateau
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (O : Set (Completion.Ambient d)) (hO : IsOpen O)
    (hs : range (Completion.surfaceMap d) ⊆ O) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ χ : Completion.Ambient d → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O ∧
      (∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0) ∧
      ∃ V : Set (Completion.Ambient d), IsOpen V ∧
        range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O ∧
        ∀ y ∈ closure V, χ y = 1 := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  let _ : SigmaCompactSpace (Completion.Ambient d) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : ParacompactSpace (Completion.Ambient d) :=
    paracompact_of_locallyCompact_sigmaCompact
  -- These instances use second countability of the ambient completion.
  let _ : NormalSpace (Completion.Ambient d) :=
    NormalSpace.of_paracompactSpace_r1Space
  have hd : Disjoint Oᶜ (range (Completion.surfaceMap d)) :=
    Set.disjoint_left.mpr fun _ hy hz => hy (hs hz)
  obtain ⟨χ, hzero, hone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4) (n := ⊤)
      hO.isClosed_compl G.surfaceClosed hd
  have hsup : tsupport (fun y => χ y) ⊆ O := by
    intro y hy
    by_contra hn
    have hz : ∀ᶠ x in 𝓝 y, χ x = 0 :=
      hzero.filter_mono (nhds_le_nhdsSet hn)
    have hnot : y ∉ tsupport (fun x => χ x) := notMem_tsupport_iff_eventuallyEq.mpr hz
    exact hnot hy
  obtain ⟨V, hop, hsub, he⟩ := eventually_nhdsSet_iff_exists.mp hone
  have hclosed : IsClosed {y | χ y = 1} :=
    isClosed_eq χ.contMDiff.continuous continuous_const
  have hcl : closure V ⊆ {y | χ y = 1} := closure_minimal (fun y hy => he y hy) hclosed
  refine ⟨χ, χ.contMDiff, hb, hsup, hzero, V, hop, hsub, ?_, fun _ hy => hcl hy⟩
  intro y hy
  apply hsup
  apply subset_closure
  change χ y ≠ 0
  have h : χ y = 1 := hcl hy
  rw [h]
  exact one_ne_zero

-- Differentiate P only over the given open set. The tangent map here is
-- the ordinary tangent map at all points of the preimage of that set.
private theorem smooth_replacement
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (O : Set M) (hO : IsOpen O) (P : M → M)
    (hP : ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O)
    (b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (hb : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) M => b t.proj t.2))
    (χ : M → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (hzero : ∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0) :
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    let A := fun y => (1 - χ y) • b y + χ y • R y
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) M => A t.proj t.2) := by
  intro R A
  let pr : TangentBundle (𝓡 4) M → M := Bundle.TotalSpace.proj
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ pr :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have ht : ContMDiffOn (𝓡 4).tangent (𝓡 4).tangent ∞
      (tangentMap (𝓡 4) (𝓡 4) P) (pr ⁻¹' O) := by
    apply (hP.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hO.uniqueMDiffOn).congr
    intro w hw
    have hy : w.proj ∈ O := hw
    exact (tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ hy)
      ((hP.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp))).symm
  have hc : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ (fun t => χ (pr t)) :=
    hχ.comp hp
  have hs : ContDiff ℝ ∞ (fun x : ℝ => 1 - x) := by fun_prop
  have hs' : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞ (fun t => 1 - χ (pr t)) :=
    hs.contMDiff.comp hc
  intro t
  by_cases hy : pr t ∈ O
  · have hn : pr ⁻¹' O ∈ 𝓝 t := (hO.preimage hp.continuous).mem_nhds hy
    have hR : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun w : TangentBundle (𝓡 4) M => R w.proj w.2) t :=
      (hb (tangentMap (𝓡 4) (𝓡 4) P t)).comp t (ht.contMDiffAt hn)
    exact ((hs' t).mul (hb t)).add ((hc t).mul hR)
  · have hz : ∀ᶠ y in 𝓝 (pr t), χ y = 0 :=
      hzero.filter_mono (nhds_le_nhdsSet hy)
    apply (hb t).congr_of_eventuallyEq
    filter_upwards [(hp.continuous.tendsto t).eventually hz] with w hw
    change χ w.proj = 0 at hw
    simp [A, hw]

-- The same radius works for a compact patch of axis centers, on a
-- neighborhood of those centers, and for every degree. The two factors
-- are separated before applying the norm identity for the angular map.
private theorem compact_normal_window
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (V : Set (Completion.Ambient d)) (hV : IsOpen V)
    (hs : range (Completion.surfaceMap d) ⊆ V)
    (C : AdaptedNormalChart G) (S : Set (Model 4)) (hS : IsCompact S)
    (hsrc : S ⊆ C.chart.source) (haxis : ∀ z ∈ S, z 2 = 0 ∧ z 3 = 0) :
    ∃ W : Set (Model 4), IsOpen W ∧ S ⊆ W ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ W, ∀ v : Model 2, ‖v‖ ≤ r →
      z + normalInclusion v ∈ C.chart.source ∧
      C.chart (z + normalInclusion v) ∈ V ∧
      ∀ ν : ℕ, z + normalInclusion (NormalCone.coverMap ν v) ∈ C.chart.source ∧
        C.chart (z + normalInclusion (NormalCone.coverMap ν v)) ∈ V := by
  let U := C.chart.source ∩ C.chart ⁻¹' V
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hc : ContinuousAt C.chart z := C.chart.continuousAt hz.1
    exact inter_mem (C.chart.open_source.mem_nhds hz.1)
      (hc.preimage_mem_nhds (hV.mem_nhds hz.2))
  have hu : S ⊆ U := by
    intro z hz
    exact ⟨hsrc hz, hs ((C.surface_iff z (hsrc hz)).mpr (haxis z hz))⟩
  let J : Model 4 × Model 2 → Model 4 := fun x => x.1 + normalInclusion x.2
  have hc : Continuous J := continuous_fst.add (normalInclusion.continuous.comp continuous_snd)
  have hsub : S ×ˢ ({0} : Set (Model 2)) ⊆ J ⁻¹' U := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    have h : v = 0 := hv
    change z + normalInclusion v ∈ U
    rw [h, map_zero, add_zero]
    exact hu hz
  obtain ⟨W, D, hw, hd, hsw, hzero, hprod⟩ :=
    generalized_tube_lemma hS isCompact_singleton (ho.preimage hc) hsub
  have hd0 : (0 : Model 2) ∈ D := hzero (mem_singleton 0)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hd.mem_nhds hd0)
  have step (z : Model 4) (hz : z ∈ W) (v : Model 2) (hv : ‖v‖ ≤ r) :
      z + normalInclusion v ∈ U := by
    have hv' : v ∈ Metric.closedBall (0 : Model 2) r := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact hprod (show (z, v) ∈ W ×ˢ D from ⟨hz, hball hv'⟩)
  refine ⟨W, hw, hsw, r, hr, ?_⟩
  intro z hz v hv
  have h := step z hz v hv
  refine ⟨h.1, h.2, ?_⟩
  intro ν
  exact step z hz (NormalCone.coverMap ν v) (by rwa [NormalCone.coverMap_norm])

-- Over an actual axis center, the translated normal disk is the one
-- entering the definition of the uniformizing source. In particular
-- the bound on the normal radius is independent of the angular degree.
private theorem normal_disk_coordinates
    (ν : ℕ) (z : Model 4) (hz : z 2 = 0 ∧ z 3 = 0) (v : Model 2) :
    normalUniformizingCoordinates ν (z + normalInclusion v) =
      z + normalInclusion (NormalCone.coverMap ν v) := by
  have ht (w : Model 4) :
      tangentialProjection w 0 = w 0 ∧ tangentialProjection w 1 = w 1 ∧
      tangentialProjection w 2 = 0 ∧ tangentialProjection w 3 = 0 := by
    simp [tangentialProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hn (w : Model 4) :
      normalProjection w 0 = w 2 ∧ normalProjection w 1 = w 3 := by
    simp [normalProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hi :
      normalInclusion v 0 = 0 ∧ normalInclusion v 1 = 0 ∧
      normalInclusion v 2 = v 0 ∧ normalInclusion v 3 = v 1 := by
    simp [normalInclusion, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hbase : tangentialProjection (z + normalInclusion v) = z := by
    ext i
    fin_cases i <;> simp [ht, hi, hz.1, hz.2]
  have hnormal : normalProjection (z + normalInclusion v) = v := by
    ext i
    fin_cases i <;> simp [hn, hi, hz.1, hz.2]
  rw [normalUniformizingCoordinates, hbase, hnormal]

-- Equality as covectors on an open germ also identifies the scalar
-- derivatives used in the two differentiated terms of Cartan's formula.
private theorem local_derivatives
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (A B : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (q : M) (he : ∀ᶠ y in 𝓝 q, A y = B y)
    (X : ∀ y : M, TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun y => A y (X y)) q =
      mvfderiv (𝓡 4) (fun y => B y (X y)) q := by
  have h : (fun y => A y (X y)) =ᶠ[𝓝 q] (fun y => B y (X y)) := by
    filter_upwards [he] with y hy
    rw [hy]
  unfold mvfderiv
  rw [h.mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- A single cutoff works for the entire closed surface. The replacement
is smooth on the ambient manifold, agrees on the prescribed set, and
has the indicated normal radii on compact pieces of every adapted chart. -/
theorem oneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (O : Set (Completion.Ambient d)), IsOpen O →
    range (Completion.surfaceMap d) ⊆ O →
    ∀ P : Completion.Ambient d → Completion.Ambient d,
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∀ Y : Set (Completion.Ambient d), (∀ y ∈ Y ∩ O, b y = R y) →
    ∃ (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O ∧
      (∀ y, A y = (1 - χ y) • b y + χ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => A t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0 ∧ A y = b y) ∧
      (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ χ y = 1 ∧ A y = R y) ∧
      (∀ y ∈ Y, A y = b y) ∧
      (∀ (X : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y),
        (∀ q ∉ O, mvfderiv (𝓡 4) (fun y => A y (X y)) q =
          mvfderiv (𝓡 4) (fun y => b y (X y)) q) ∧
        (∀ q ∈ V, mvfderiv (𝓡 4) (fun y => A y (X y)) q =
          mvfderiv (𝓡 4) (fun y => R y (X y)) q)) ∧
      ∀ (C : AdaptedNormalChart G) (S : Set (Model 4)), IsCompact S →
        S ⊆ C.chart.source → (∀ z ∈ S, z 2 = 0 ∧ z 3 = 0) →
        ∃ W : Set (Model 4), IsOpen W ∧ S ⊆ W ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z ∈ W, ∀ v : Model 2, ‖v‖ ≤ r →
          z + normalInclusion v ∈ C.chart.source ∧
          C.chart (z + normalInclusion v) ∈ V ∧
          (z 2 = 0 ∧ z 3 = 0 → ∀ ν : ℕ,
            let w := z + normalInclusion v
            let q := uniformizingMap G ν C w
            w ∈ uniformizingSource G ν C ∧ q ∈ V ∧ χ q = 1 ∧ A q = R q) := by
  intro K d G O hO hs P hP b hb R Y hY
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨χ, hχ, hi, hsup, hzero, V, hop, hsub, hcl, hone⟩ :=
    surface_plateau G O hO hs
  let A := fun y => (1 - χ y) • b y + χ y • R y
  have hfar : ∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0 ∧ A y = b y := by
    filter_upwards [hzero] with y hy
    exact ⟨hy, by simp [A, hy]⟩
  have hnear (y) (hy : y ∈ closure V) : χ y = 1 ∧ A y = R y := by
    have h := hone y hy
    exact ⟨h, by simp [A, h]⟩
  have hplateau : ∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)),
      y ∈ V ∧ χ y = 1 ∧ A y = R y := by
    apply eventually_nhdsSet_iff_exists.mpr
    refine ⟨V, hop, hsub, ?_⟩
    intro y hy
    exact ⟨hy, hnear y (subset_closure hy)⟩
  have hext (q) (hq : q ∉ O) : ∀ᶠ y in 𝓝 q, A y = b y :=
    (hfar.filter_mono (nhds_le_nhdsSet hq)).mono fun _ h => h.2
  have hint (q) (hq : q ∈ V) : ∀ᶠ y in 𝓝 q, A y = R y := by
    filter_upwards [hop.mem_nhds hq] with y hy
    exact (hnear y (subset_closure hy)).2
  have hfix (y) (hy : y ∈ Y) : A y = b y := by
    by_cases ho : y ∈ O
    · have he : b y = R y := hY y ⟨hy, ho⟩
      change (1 - χ y) • b y + χ y • R y = b y
      rw [← he, ← add_smul, sub_add_cancel, one_smul]
    · exact (hext y ho).self_of_nhds
  refine ⟨χ, A, V, hχ, hi, hsup, hop, hsub, hcl, fun _ => rfl,
    smooth_replacement O hO P hP b hb χ hχ hzero, hfar, hnear, hplateau, hfix, ?_, ?_⟩
  · intro X
    exact ⟨fun q hq => local_derivatives A b q (hext q hq) X,
      fun q hq => local_derivatives A R q (hint q hq) X⟩
  · intro C S hS hsrc haxis
    obtain ⟨W, hw, hsw, r, hr, hwin⟩ :=
      compact_normal_window G V hop hsub C S hS hsrc haxis
    refine ⟨W, hw, hsw, r, hr, ?_⟩
    intro z hz v hv
    obtain ⟨hchart, hV, hcover⟩ := hwin z hz v hv
    refine ⟨hchart, hV, ?_⟩
    intro hax ν w q
    have hcoords : normalUniformizingCoordinates ν w =
        z + normalInclusion (NormalCone.coverMap ν v) :=
      normal_disk_coordinates ν z hax v
    have hw' : w ∈ uniformizingSource G ν C := by
      change normalUniformizingCoordinates ν w ∈ C.chart.source
      rw [hcoords]
      exact (hcover ν).1
    have hq : q ∈ V := by
      change C.chart (normalUniformizingCoordinates ν w) ∈ V
      rw [hcoords]
      exact (hcover ν).2
    exact ⟨hw', hq, hnear q (subset_closure hq)⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (O : Set (Completion.Ambient d)), IsOpen O →
    range (Completion.surfaceMap d) ⊆ O →
    ∀ P : Completion.Ambient d → Completion.Ambient d,
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ P O →
    ∀ b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ,
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let R := fun y => (b (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)
    ∀ Y : Set (Completion.Ambient d), (∀ y ∈ Y ∩ O, b y = R y) →
    ∃ (χ : Completion.Ambient d → ℝ)
      (A : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (V : Set (Completion.Ambient d)),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ O ∧
      IsOpen V ∧ range (Completion.surfaceMap d) ⊆ V ∧ closure V ⊆ O ∧
      (∀ y, A y = (1 - χ y) • b y + χ y • R y) ∧
      ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => A t.proj t.2) ∧
      (∀ᶠ y in 𝓝ˢ Oᶜ, χ y = 0 ∧ A y = b y) ∧
      (∀ y ∈ closure V, χ y = 1 ∧ A y = R y) ∧
      (∀ᶠ y in 𝓝ˢ (range (Completion.surfaceMap d)), y ∈ V ∧ χ y = 1 ∧ A y = R y) ∧
      (∀ y ∈ Y, A y = b y) ∧
      (∀ (X : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y),
        (∀ q ∉ O, mvfderiv (𝓡 4) (fun y => A y (X y)) q =
          mvfderiv (𝓡 4) (fun y => b y (X y)) q) ∧
        (∀ q ∈ V, mvfderiv (𝓡 4) (fun y => A y (X y)) q =
          mvfderiv (𝓡 4) (fun y => R y (X y)) q)) ∧
      ∀ (C : AdaptedNormalChart G) (S : Set (Model 4)), IsCompact S →
        S ⊆ C.chart.source → (∀ z ∈ S, z 2 = 0 ∧ z 3 = 0) →
        ∃ W : Set (Model 4), IsOpen W ∧ S ⊆ W ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z ∈ W, ∀ v : Model 2, ‖v‖ ≤ r →
          z + normalInclusion v ∈ C.chart.source ∧
          C.chart (z + normalInclusion v) ∈ V ∧
          (z 2 = 0 ∧ z 3 = 0 → ∀ ν : ℕ,
            let w := z + normalInclusion v
            let q := uniformizingMap G ν C w
            w ∈ uniformizingSource G ν C ∧ q ∈ V ∧ χ q = 1 ∧ A q = R q) := oneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothCutoffReplacesTheAmbientCovectorNearTheWholeSurface
