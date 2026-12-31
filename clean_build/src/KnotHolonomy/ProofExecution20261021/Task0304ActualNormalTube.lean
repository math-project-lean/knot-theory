import KnotHolonomy.ProofExecution20261021.Task0304ActualNormalAdditionLocalInverse
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic

/-!
SOURCE ONLY: this draft has no Lean/native/printer or kernel credit.
The actual M366 every-zero local inverse supplies the conditional local
injectivity used by the literal M368 compact fragment copied privately below.
A separate compact zero-capture radius ensures the final disk is covered by
those actual local sources. The same captured disk is globally injective.

The image is the actual affine addition image, with inherited topology. Its
Opens wrapper installs the canonical ambient E4 charts. Both inverse base and
normal-vector components are proved smooth using actual all-target local IFT
coordinates, local/global inverse uniqueness and eventual equality. No smooth
normal-bundle atlas, global frame, orientation, action or tube is an input.
Empty X is allowed; no total inverse from all E4 into N is manufactured.

Only an ambient E4 tube is asserted. No unit-ball interior margin follows from
norm(i p)<=1. No W, framing, meridian sign, Gauss/core or03.06 claim is added.
Actual strict M366/dependency artifacts must be bound before future native use.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTube

open Task0304ActualPacketNormalPlanes Task0304ActualNormalTotalSpace
open Task0304ActualNormalAdditionLocalInverse

-- Literal M368 fragment, privately integrated without changing its statements/body.
private def normalZero (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X) : normalTotalSpace X i :=
  ⟨(p,0),(normalPlane X i p).zero_mem⟩

private def normalAddition (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) : normalTotalSpace X i → SphereChart.E4 :=
  fun z => i z.val.1 + z.val.2

private theorem normal_open_zero_product
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X)
    (Up : Set (normalTotalSpace X i)) (hUp : IsOpen Up)
    (hp : (⟨(p,0),(normalPlane X i p).zero_mem⟩ :
      normalTotalSpace X i) ∈ Up) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∃ r : ℝ, 0 < r ∧
        ∀ z : normalTotalSpace X i,
          z.val.1 ∈ W → ‖z.val.2‖ < r → z ∈ Up := by
  have hInd : Topology.IsInducing
      (Subtype.val : normalTotalSpace X i → X × SphereChart.E4) :=
    Topology.IsInducing.subtypeVal
  obtain ⟨O,hO,hpre⟩ := hInd.isOpen_iff.mp hUp
  have hpO : (p,(0 : SphereChart.E4)) ∈ O := by
    have hp' : (⟨(p,0),(normalPlane X i p).zero_mem⟩ :
        normalTotalSpace X i) ∈
        (Subtype.val : normalTotalSpace X i → X × SphereChart.E4) ⁻¹' O := by
      rw [hpre]
      exact hp
    exact hp'
  obtain ⟨W,V,hW,hpW,hV,h0V,hWV⟩ :=
    mem_nhds_prod_iff'.mp (hO.mem_nhds hpO)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  refine ⟨W,hW,hpW,r,hr,?_⟩
  intro z hzW hzr
  have hzV : z.val.2 ∈ V := hball (by
    change dist z.val.2 (0 : SphereChart.E4) < r
    simpa only [dist_zero_right] using hzr)
  have hzpre : z ∈
      (Subtype.val : normalTotalSpace X i → X × SphereChart.E4) ⁻¹' O :=
    hWV ⟨hzW,hzV⟩
  rw [hpre] at hzpre
  exact hzpre


/-- A finite family of positive radii admits a strictly smaller positive bound.
The empty family is handled by the arbitrary bound1. -/
private theorem finite_positive_radius_bound
    {α : Type u} (s : Finset α) (r : α → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ s, η < r a := by
  classical
  revert hr
  induction s using Finset.induction_on with
  | empty =>
      intro hr
      exact ⟨1,by norm_num,by simp⟩
  | @insert a s ha ih =>
      intro hr
      have hra : 0 < r a := hr a (Finset.mem_insert_self a s)
      have hrs : ∀ b ∈ s, 0 < r b := fun b hb =>
        hr b (Finset.mem_insert_of_mem hb)
      obtain ⟨η,hη,hηr⟩ := ih hrs
      refine ⟨min (r a / 2) η,lt_min (half_pos hra) hη,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hra)
      · exact lt_of_le_of_lt (min_le_right _ _) (hηr b hbs)

/-- Conditional compact global injectivity of the actual normal addition map.
No local geometric supplier is concluded here: hLocal is an explicit duty of
the separate actual local-IFT construction. Empty X is allowed. -/
private theorem compact_normal_addition_injective_of_local
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4) (hi : _root_.Topology.IsEmbedding i)
    (hLocal : ∀ p : X, ∃ Up : Set (normalTotalSpace X i),
      IsOpen Up ∧ normalZero X i p ∈ Up ∧
        Set.InjOn (normalAddition X i) Up) :
    ∃ ε : ℝ, 0 < ε ∧
      Set.InjOn (normalAddition X i)
        {z : normalTotalSpace X i | ‖z.val.2‖ < ε} := by
  classical
  choose U hUopen hUzero hUinj using hLocal
  have hProduct : ∀ p : X,
      ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z : normalTotalSpace X i,
          z.val.1 ∈ W → ‖z.val.2‖ < r → z ∈ U p := by
    intro p
    exact normal_open_zero_product X i p (U p) (hUopen p) (hUzero p)
  choose W hWopen hpW r hrpos hWsub using hProduct
  have hCoverAll : (Set.univ : Set X) ⊆ ⋃ p : X, W p := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨p,hpW p⟩
  obtain ⟨J,hCover⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
      W hWopen hCoverAll
  obtain ⟨η,hη,hηr⟩ := finite_positive_radius_bound J r
    (fun p hp => hrpos p)
  let D : Set (X × X) := ⋃ p ∈ J, (W p) ×ˢ (W p)
  have hDopen : IsOpen D := by
    exact isOpen_biUnion fun p hp => (hWopen p).prod (hWopen p)
  have hDiag : ∀ p : X, (p,p) ∈ D := by
    intro p
    obtain ⟨q,hqJ,hpq⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_univ p))
    exact Set.mem_iUnion₂.mpr ⟨q,hqJ,⟨hpq,hpq⟩⟩
  have hCcompact : IsCompact (Dᶜ : Set (X × X)) :=
    hDopen.isClosed_compl.isCompact
  have hdist : Continuous (fun a : X × X => dist (i a.1) (i a.2)) :=
    (hi.continuous.comp continuous_fst).dist
      (hi.continuous.comp continuous_snd)
  have hdistPos : ∀ a ∈ Dᶜ, (0 : ℝ) < dist (i a.1) (i a.2) := by
    intro a ha
    apply dist_pos.mpr
    intro heq
    have hbase : a.1 = a.2 := hi.injective heq
    apply ha
    change (a.1,a.2) ∈ D
    rw [hbase]
    exact hDiag a.2
  -- The exact compact API internally treats empty D-complement separately.
  obtain ⟨δ,hδ,hδlower⟩ :=
    hCcompact.exists_forall_le' hdist.continuousOn hdistPos
  let ε : ℝ := min η (δ / 3) / 2
  have hmin : 0 < min η (δ / 3) := lt_min hη (div_pos hδ (by norm_num))
  have hε : 0 < ε := half_pos hmin
  have hεmin : ε < min η (δ / 3) := half_lt_self hmin
  have hεη : ε < η := lt_of_lt_of_le hεmin (min_le_left _ _)
  have hεδ : ε < δ / 3 := lt_of_lt_of_le hεmin (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  intro z hz z' hz' hT
  by_cases hNear : (z.val.1,z'.val.1) ∈ D
  · obtain ⟨p,hpJ,hzp,hz'p⟩ := Set.mem_iUnion₂.mp hNear
    have hzRadius : ‖z.val.2‖ < r p :=
      lt_trans (lt_trans hz hεη) (hηr p hpJ)
    have hz'Radius : ‖z'.val.2‖ < r p :=
      lt_trans (lt_trans hz' hεη) (hηr p hpJ)
    exact hUinj p (hWsub p z hzp hzRadius) (hWsub p z' hz'p hz'Radius) hT
  · have hδle : δ ≤ dist (i z.val.1) (i z'.val.1) :=
      hδlower (z.val.1,z'.val.1) hNear
    have hzδ : ‖z.val.2‖ < δ / 3 :=
      lt_trans hz hεδ
    have hz'δ : ‖z'.val.2‖ < δ / 3 :=
      lt_trans hz' hεδ
    have hsum : ‖z.val.2‖ + ‖z'.val.2‖ < δ := by
      linarith
    change i z.val.1 + z.val.2 = i z'.val.1 + z'.val.2 at hT
    have hDiff : i z.val.1 - i z'.val.1 = z'.val.2 - z.val.2 := by
      calc
        i z.val.1 - i z'.val.1 =
            (i z.val.1 + z.val.2) - (i z'.val.1 + z.val.2) := by abel
        _ = (i z'.val.1 + z'.val.2) - (i z'.val.1 + z.val.2) := by rw [hT]
        _ = z'.val.2 - z.val.2 := by abel
    have hBound : dist (i z.val.1) (i z'.val.1) ≤
        ‖z.val.2‖ + ‖z'.val.2‖ := by
      rw [dist_eq_norm,hDiff]
      calc
        ‖z'.val.2 - z.val.2‖ ≤ ‖z'.val.2‖ + ‖z.val.2‖ := norm_sub_le _ _
        _ = ‖z.val.2‖ + ‖z'.val.2‖ := add_comm _ _
    exact False.elim ((not_lt_of_ge hδle) (lt_of_le_of_lt hBound hsum))


/-- A second compact radius captures every small normal in the actual open union.
The finite-cover proof also treats empty X without choosing a base point. -/
private theorem compact_normal_disk_subset_open
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [CompactSpace X]
    (i : X → SphereChart.E4) (O : Set (normalTotalSpace X i))
    (hO : IsOpen O) (hZero : ∀ p : X, normalZero X i p ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧
      {z : normalTotalSpace X i | ‖z.val.2‖ < δ} ⊆ O := by
  classical
  have hProduct : ∀ p : X,
      ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
        ∃ r : ℝ, 0 < r ∧ ∀ z : normalTotalSpace X i,
          z.val.1 ∈ W → ‖z.val.2‖ < r → z ∈ O := by
    intro p
    exact normal_open_zero_product X i p O hO (hZero p)
  choose W hW hpW r hr hCapture using hProduct
  have hCover : (Set.univ : Set X) ⊆ ⋃ p : X, W p := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨p,hpW p⟩
  obtain ⟨J,hJ⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    W hW hCover
  obtain ⟨δ,hδ,hδr⟩ := finite_positive_radius_bound J r (fun p hp => hr p)
  refine ⟨δ,hδ,?_⟩
  intro z hz
  obtain ⟨p,hpJ,hzp⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ z.val.1))
  exact hCapture p z hzp (lt_trans hz (hδr p hpJ))

/-- Only the actual M366 fields needed by globalization, on the SAME instances. -/
private structure LocalNormalData
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4) (p : X) where
  d : OpenPartialHomeomorph X Plane
  V : Set Plane
  A : Plane → Plane →L[ℝ] SphereChart.E4
  κ : OpenPartialHomeomorph (normalTotalSpace X i) (Plane × Plane)
  G : OpenPartialHomeomorph (Plane × Plane) SphereChart.E4
  h : OpenPartialHomeomorph (normalTotalSpace X i) SphereChart.E4
  d_mem : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X
  V_open : IsOpen V
  V_sub : V ⊆ d.target
  A_smooth : ContDiffOn ℝ ∞ A V
  κ_target : κ.target = V ×ˢ (Set.univ : Set Plane)
  κ_inverse : ∀ w ∈ κ.target, (κ.symm w).val = (d.symm w.1,A w.1 w.2)
  G_source : G.source ⊆ κ.target
  G_inverse_smooth : ContDiffOn ℝ ∞ G.symm G.target
  h_eq : h = κ.trans G
  zero_source : normalZero X i p ∈ h.source
  forward : ∀ z ∈ h.source, h z = normalAddition X i z
  h_target : h.target = G.target

private theorem localNormalData_nonempty
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p)) (p : X) :
    Nonempty (LocalNormalData X i p) := by
  obtain ⟨d,V,A,κ,G,B,h,hd,hp,hV,hpV,hVsub,hA,hFrame,hκtarget,hκp,hκzero,
    hκforward,hκinverse,hGzero,hGκ,hGforward,hGsm,hGinv,hB,hDeriv,hDef,hzeroh,
    hTzero,hT,htarget,hcoords,hInvcoords⟩ :=
    actual_normal_addition_local_inverse X i hiSmooth hiImm p
  refine ⟨{
    d := d
    V := V
    A := A
    κ := κ
    G := G
    h := h
    d_mem := hd
    V_open := hV
    V_sub := hVsub
    A_smooth := hA
    κ_target := hκtarget
    κ_inverse := hκinverse
    G_source := hGκ
    G_inverse_smooth := hGinv
    h_eq := hDef
    zero_source := ?_
    forward := ?_
    h_target := htarget
  }⟩
  · simpa only [normalZero] using hzeroh
  · simpa only [normalAddition] using hT

private theorem local_inverse_pair
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4) (p : X)
    (L : LocalNormalData X i p) (y : SphereChart.E4) (hy : y ∈ L.h.target) :
    (L.h.symm y).val =
      (L.d.symm (L.G.symm y).1,L.A (L.G.symm y).1 (L.G.symm y).2) := by
  have hyG : y ∈ L.G.target := by simpa only [L.h_target] using hy
  have hw : L.G.symm y ∈ L.κ.target := L.G_source (L.G.map_target hyG)
  calc
    (L.h.symm y).val = (L.κ.symm (L.G.symm y)).val := by rw [L.h_eq]; rfl
    _ = _ := L.κ_inverse (L.G.symm y) hw

private theorem local_components_smooth
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4) (p : X)
    (L : LocalNormalData X i p) :
    ContMDiffOn 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞
      (fun y => L.d.symm (L.G.symm y).1) L.h.target ∧
    ContDiffOn ℝ ∞ (fun y => L.A (L.G.symm y).1 (L.G.symm y).2) L.h.target := by
  have hGsrcV : L.G.source ⊆ L.V ×ˢ (Set.univ : Set Plane) := by
    rw [← L.κ_target]
    exact L.G_source
  constructor
  · intro y hy
    have hyG : y ∈ L.G.target := by simpa only [L.h_target] using hy
    have hg := L.G_inverse_smooth.contDiffAt (L.G.open_target.mem_nhds hyG)
    have hqV : (L.G.symm y).1 ∈ L.V := (hGsrcV (L.G.map_target hyG)).1
    have hdsm := contMDiffAt_symm_of_mem_maximalAtlas L.d_mem (L.V_sub hqV)
    exact (hdsm.comp y hg.fst.contMDiffAt).contMDiffWithinAt
  · intro y hy
    have hyG : y ∈ L.G.target := by simpa only [L.h_target] using hy
    have hg := L.G_inverse_smooth.contDiffAt (L.G.open_target.mem_nhds hyG)
    have hqV : (L.G.symm y).1 ∈ L.V := (hGsrcV (L.G.map_target hyG)).1
    have hAAt := L.A_smooth.contDiffAt (L.V_open.mem_nhds hqV)
    exact ((hAAt.comp y hg.fst).clm_apply hg.snd).contDiffWithinAt

/-- Smoothness concerns the two actual inverse components on one canonical Opens
image. No smooth structure is installed on the normal total space. -/
private theorem inverse_components_smooth
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (L : ∀ p : X, LocalNormalData X i p)
    (S : Set (normalTotalSpace X i)) (hS : IsOpen S)
    (hCover : S ⊆ ⋃ p : X, (L p).h.source)
    (hInj : Set.InjOn (normalAddition X i) S)
    (hU : IsOpen (normalAddition X i '' S))
    (H : S ≃ₜ (⟨normalAddition X i '' S,hU⟩ : TopologicalSpace.Opens SphereChart.E4))
    (hH : ∀ z : S, (H z).val = normalAddition X i z.val) :
    ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞
      (fun y => (H.symm y).val.val.1) ∧
    ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
      (fun y => (H.symm y).val.val.2) := by
  let U : TopologicalSpace.Opens SphereChart.E4 := ⟨normalAddition X i '' S,hU⟩
  have hAt : ∀ y : U,
      ContMDiffAt 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞
        (fun y' : U => (H.symm y').val.val.1) y ∧
      ContMDiffAt 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
        (fun y' : U => (H.symm y').val.val.2) y := by
    intro y
    let z : S := H.symm y
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hCover z.property)
    let l : LocalNormalData X i p := L p
    let W : Set SphereChart.E4 := l.h '' (S ∩ l.h.source)
    have hWopen : IsOpen W :=
      l.h.isOpen_image_of_subset_source (hS.inter l.h.open_source) Set.inter_subset_right
    have hzForward : normalAddition X i z.val = y.val :=
      (hH z).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
    have hyW : y.val ∈ W :=
      ⟨z.val,⟨z.property,hp⟩,(l.forward z.val hp).trans hzForward⟩
    have hWtarget : W ⊆ l.h.target := by
      rintro a ⟨w,hw,rfl⟩
      exact l.h.map_source hw.2
    have hInv : ∀ y' : U, y'.val ∈ W → (H.symm y').val = l.h.symm y'.val := by
      intro y' hy'
      obtain ⟨w,hw,hwEq⟩ := hy'
      have hwT : normalAddition X i w = y'.val :=
        (l.forward w hw.2).symm.trans hwEq
      have hzT : normalAddition X i (H.symm y').val = y'.val :=
        (hH (H.symm y')).symm.trans (congrArg Subtype.val (H.apply_symm_apply y'))
      have heq : (H.symm y').val = w :=
        hInj (H.symm y').property hw.1 (hzT.trans hwT.symm)
      calc
        (H.symm y').val = w := heq
        _ = l.h.symm y'.val := by rw [← hwEq]; exact (l.h.left_inv hw.2).symm
    have hPair : ∀ y' : U, y'.val ∈ W →
        (H.symm y').val.val =
          (l.d.symm (l.G.symm y'.val).1,l.A (l.G.symm y'.val).1 (l.G.symm y'.val).2) := by
      intro y' hy'
      rw [hInv y' hy']
      exact local_inverse_pair X i p l y'.val (hWtarget hy')
    have hEventually : ∀ᶠ y' : U in 𝓝 y, y'.val ∈ W :=
      (hWopen.preimage continuous_subtype_val).mem_nhds hyW
    have hEqBase : (fun y' : U => (H.symm y').val.val.1) =ᶠ[𝓝 y]
        (fun y' : U => l.d.symm (l.G.symm y'.val).1) :=
      hEventually.mono (fun y' hy' => congrArg Prod.fst (hPair y' hy'))
    have hEqVector : (fun y' : U => (H.symm y').val.val.2) =ᶠ[𝓝 y]
        (fun y' : U => l.A (l.G.symm y'.val).1 (l.G.symm y'.val).2) :=
      hEventually.mono (fun y' hy' => congrArg Prod.snd (hPair y' hy'))
    have hyTarget : y.val ∈ l.h.target := hWtarget hyW
    have hbAmbient := (local_components_smooth X i p l).1.contMDiffAt
      (l.h.open_target.mem_nhds hyTarget)
    have hvAmbient := ((local_components_smooth X i p l).2.contDiffAt
      (l.h.open_target.mem_nhds hyTarget)).contMDiffAt
    have hbLocal : ContMDiffAt 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞
        (fun y' : U => l.d.symm (l.G.symm y'.val).1) y :=
      contMDiffAt_subtype_iff.mpr hbAmbient
    have hvLocal : ContMDiffAt 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞
        (fun y' : U => l.A (l.G.symm y'.val).1 (l.G.symm y'.val).2) y :=
      contMDiffAt_subtype_iff.mpr hvAmbient
    exact ⟨hbLocal.congr_of_eventuallyEq hEqBase,hvLocal.congr_of_eventuallyEq hEqVector⟩
  exact ⟨fun y => (hAt y).1,fun y => (hAt y).2⟩

/-- The actual compact embedded smooth surface has an ambient normal disk tube,
with smooth actual inverse base/vector components on its canonical open image. -/
theorem actual_compact_normal_tube :
∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] [CompactSpace X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (hiEmbedding : _root_.Topology.IsEmbedding i),
let N := normalTotalSpace X i
let T : N → SphereChart.E4 := fun z => i z.val.1 + z.val.2
∃ (ε : ℝ) (hε : 0 < ε),
  let D : Set N := {z | ‖z.val.2‖ < ε}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let π : U → X := fun y => (H.symm y).val.val.1
      let ν : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ π ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ ν ∧
      (∀ y : U, ν y ∈ normalPlane X i (π y) ∧ ‖ν y‖ < ε ∧
        i (π y) + ν y = y.val) ∧
      (∀ p : X, ∃ hp : ‖(0 : SphereChart.E4)‖ < ε,
        let zp : D := ⟨⟨(p,0),(normalPlane X i p).zero_mem⟩,hp⟩
        (H zp).val = i p ∧ π (H zp) = p ∧ ν (H zp) = 0) ∧
      ∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range i := by
  intro X _ _ _ _ i hiSmooth hiImm hiEmbedding
  classical
  let N := normalTotalSpace X i
  let T : N → SphereChart.E4 := normalAddition X i
  let L : ∀ p : X, LocalNormalData X i p :=
    fun p => Classical.choice (localNormalData_nonempty X i hiSmooth hiImm p)
  have hLocal : ∀ p : X, ∃ Up : Set N,
      IsOpen Up ∧ normalZero X i p ∈ Up ∧ Set.InjOn T Up := by
    intro p
    refine ⟨(L p).h.source,(L p).h.open_source,(L p).zero_source,?_⟩
    intro z hz z' hz' hEq
    apply (L p).h.injOn hz hz'
    rw [(L p).forward z hz,(L p).forward z' hz']
    exact hEq
  obtain ⟨ε0,hε0,hInj0⟩ := compact_normal_addition_injective_of_local X i hiEmbedding hLocal
  let O : Set N := ⋃ p : X, (L p).h.source
  have hOopen : IsOpen O := isOpen_iUnion (fun p => (L p).h.open_source)
  have hOzero : ∀ p : X, normalZero X i p ∈ O := by
    intro p
    exact Set.mem_iUnion.mpr ⟨p,(L p).zero_source⟩
  obtain ⟨δ,hδ,hCapture⟩ := compact_normal_disk_subset_open X i O hOopen hOzero
  let ε : ℝ := min ε0 δ
  have hε : 0 < ε := lt_min hε0 hδ
  let D : Set N := {z | ‖z.val.2‖ < ε}
  have hDopen : IsOpen D :=
    isOpen_lt (continuous_subtype_val.snd.norm) continuous_const
  have hDinj : Set.InjOn T D := by
    apply hInj0.mono
    intro z hz
    exact lt_of_lt_of_le hz (min_le_left ε0 δ)
  have hDCover : D ⊆ O := by
    intro z hz
    exact hCapture (lt_of_lt_of_le hz (min_le_right ε0 δ))
  have hOn : IsLocalHomeomorphOn T O := by
    refine IsLocalHomeomorphOn.mk T O ?_
    intro z hz
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hz
    exact ⟨(L p).h,hp,fun z hz => ((L p).forward z hz).symm⟩
  have hSub : IsLocalHomeomorph (Subtype.val : D → N) :=
    hDopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hTdisk : IsLocalHomeomorph (D.domRestrict T) := by
    change IsLocalHomeomorph (T ∘ (Subtype.val : D → N))
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    exact hOn.comp hSub.isLocalHomeomorphOn (fun z _hz => hDCover z.property)
  have hImage : (D.domRestrict T) '' (Set.univ : Set D) = T '' D := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,Set.mem_univ _,rfl⟩
  have hU : IsOpen (T '' D) := by
    rw [← hImage]
    exact hTdisk.isOpenMap Set.univ isOpen_univ
  let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
  let H : D ≃ₜ U :=
    (Equiv.Set.imageOfInjOn T D hDinj).toHomeomorphOfContinuousOpen
      (hTdisk.continuous.codRestrict (fun z : D => Set.mem_image_of_mem T z.property))
      (hTdisk.isOpenMap.codRestrict (fun z : D => Set.mem_image_of_mem T z.property))
  have hH : ∀ z : D, (H z).val = T z.val := fun _ => rfl
  have hSmooth := inverse_components_smooth X i L D hDopen hDCover hDinj hU H hH
  refine ⟨ε,hε,hU,H,hH,hSmooth.1,hSmooth.2,?_,?_,?_⟩
  · intro y
    refine ⟨(H.symm y).val.property,(H.symm y).property,?_⟩
    exact (hH (H.symm y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
  · intro p
    have hp : ‖(0 : SphereChart.E4)‖ < ε := by simpa only [norm_zero] using hε
    let zp : D := ⟨normalZero X i p,hp⟩
    refine ⟨hp,?_,?_,?_⟩
    · exact (hH zp).trans (by simp only [T,normalAddition,zp,normalZero,add_zero])
    · change (H.symm (H zp)).val.val.1 = p
      rw [H.symm_apply_apply]
      rfl
    · change (H.symm (H zp)).val.val.2 = 0
      rw [H.symm_apply_apply]
      rfl
  · intro z hz hRange
    obtain ⟨p,hp⟩ := hRange
    let w : N := normalZero X i p
    have hw : w ∈ D := by
      change ‖(0 : SphereChart.E4)‖ < ε
      simpa only [norm_zero] using hε
    have hTw : T z.val = T w := by
      calc
        T z.val = (H z).val := (hH z).symm
        _ = i p := hp.symm
        _ = T w := by simp only [T,w,normalAddition,normalZero,add_zero]
    have hEq : z.val = w := hDinj z.property hw hTw
    apply hz
    exact congrArg (fun z : N => z.val.2) hEq

end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalTube
