import KnotHolonomy.Unknotting.DiagramEquivalence.TangencyPlaneCore
import KnotHolonomy.Unknotting.DiagramEquivalence.CommonPlaneChart
import KnotHolonomy.Unknotting.DiagramEquivalence.CommonSourceArcs

/-!
# Coherent common source and plane coordinates for actual RII events

One chosen actual branch normal form is used for both global constructions.
Actual time-zero source arcs are shrunk to one common positive source radius.
The same global source family then transports their whole interval, while the
same global supported plane family has exact polynomial values in one fixed
physical plane chart. No fixed Reidemeister replacement or exterior freezing
is included here.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CommonTangencyCoordinates
open PlanarMovieJets GenericPlanarMovie TangencyBranchNormalForm
open TangencyMoveLocalization TangencySourceArcs TripleSourceArcs
open SourceArcDiffeomorphism CommonSourceArcs

/-- The actual raw source offset at common horizontal normal coordinate q. -/
def sourceOffset {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (i : Fin 2) (t q : ℝ) : ℝ :=
  (branchSource R i t).symm (R.commonSource.symm q)

/-- The actual centered branch point at common normal coordinate q. -/
def coordinateBranch {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (i : Fin 2) (t q : ℝ) : Plane :=
  branchGerm γ₀ γ₁ i (t,sourceOffset R i t q)

/-- An actual smaller literal source arc, constructed from a proved positive
scale rather than assumed as a common attachment. -/
def shrinkSourceArc (a : Reidemeister.SourceArc) (κ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) : Reidemeister.SourceArc :=
  scaledSourceArc a.chart a.smooth a.inverse_smooth κ hκ (by
    intro s hs
    rw [a.source_eq]
    apply abs_lt.mp
    rw [abs_mul,abs_of_pos hκ]
    have hbound : κ*|s| ≤ |s| := by nlinarith [abs_nonneg s]
    exact hbound.trans_lt (abs_lt.mpr hs))

@[simp] theorem shrinkSourceArc_apply (a : Reidemeister.SourceArc) (κ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (s : ℝ) :
    (shrinkSourceArc a κ hκ hκ1).chart s = a.chart (κ*s) := rfl

theorem shrinkSourceArc_target_subset (a : Reidemeister.SourceArc) (κ : ℝ)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    (shrinkSourceArc a κ hκ hκ1).chart.target ⊆ a.chart.target :=
  scaledSourceArc_target_subset a.chart a.smooth a.inverse_smooth κ hκ _

/-- Concrete constructed data, including the exact whole closed-box model
identity. Support arcs and the fixed model source arcs have distinct roles. -/
structure Coordinates {γ₀ γ₁ : Source → Plane} (R : BranchNormalForm γ₀ γ₁)
    (θ : Fin 2 → ℝ) where
  e : Source ≃ₘ[ℝ] Plane
  Ψ : ℝ → Plane ≃ₘ[ℝ] Plane
  ρ : ℝ → CircleDiffeomorphism
  arcs : Fin 2 → Reidemeister.SourceArc
  supportArcs : Fin 2 → Reidemeister.SourceArc
  K : Set Plane
  δ : ℝ
  r : ℝ
  b : ℝ
  δ_pos : 0 < δ
  r_pos : 0 < r
  b_pos : 0 < b
  e_zero : e 0 = 0
  K_compact : IsCompact K
  plane_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => Ψ p.1 p.2)
  plane_inverse_smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => (Ψ p.1).symm p.2)
  plane_zero : ∀ z, Ψ 0 z = z
  plane_fixed : ∀ t z, z ∉ K → Ψ t z = z
  plane_endpoint : ∀ t, ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Plane) ∞ Plane,
    (∀ u : unitInterval, ∀ z, z ∉ K → Φ (u,z) = z) ∧ ∀ z, Φ.final z = Ψ t z
  source_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => ρ p.1 p.2)
  source_inverse_smooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
    (fun p : ℝ × Circle => (ρ p.1).symm p.2)
  source_zero : ∀ z, ρ 0 z = z
  source_fixed : ∀ t z, (∀ i, z ∉ (supportArcs i).chart.target) → ρ t z = z
  support_disjoint : ∀ i j, i ≠ j →
    Disjoint (supportArcs i).chart.target (supportArcs j).chart.target
  arcs_disjoint : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target
  arcs_formula : ∀ i s, |s| ≤ 10 →
    (arcs i).chart s = Circle.exp (θ i+sourceOffset R i 0 (r*s))
  closed_model : ∀ i t s, |t| ≤ δ → |s| ≤ 10 →
    R.commonSource.symm (r*s) ∈ (branchSource R i t).target ∧
    sourceOffset R i t (r*s) ∈ (branchSource R i t).source ∧
    coordinateBranch R i t (r*s) ∈ (R.plane t).source ∧
    rawModel R.scale t i (r*s) ∈ (R.plane t).target ∧
    R.plane t (coordinateBranch R i t (r*s)) = rawModel R.scale t i (r*s) ∧
    ‖coordinateBranch R i t (r*s)‖ ≤ b ∧
    ρ t ((arcs i).chart s) = Circle.exp (θ i+sourceOffset R i t (r*s)) ∧
    Ψ t (coordinateBranch R i t (r*s)) = e (rawModel R.scale t i (r*s))

/-- A scalar rescaling retains the same actual common coordinate. -/
theorem rescale_product (a c s : ℝ) (ha : a ≠ 0) : a*((c/a)*s) = c*s := by
  calc
    a*((c/a)*s) = (a*(c/a))*s := by ring
    _ = c*s := by rw [mul_div_cancel₀ c ha]

/-- Couple both genuine global constructions using the SAME actual R and
actual plane core. All final radii and fixed source arcs are constructed by a
single uniform shrink; no common-source or common-plane certificate is added. -/
theorem exists_coordinates_from_plane_core {γ₀ γ₁ : Source → Plane}
    (h₀ : ContDiff ℝ ∞ γ₀) (h₁ : ContDiff ℝ ∞ γ₁)
    (hz₀ : γ₀ (0,0) = 0) (hz₁ : γ₁ (0,0) = 0)
    (R : BranchNormalForm γ₀ γ₁) (θ : Fin 2 → ℝ)
    (hθ : Injective (fun i => Circle.exp (θ i)))
    (A : OpenPartialHomeomorph (ℝ × Plane) (ℝ × Source))
    (hA : ContDiffOn ℝ ∞ A A.source) (hAi : ContDiffOn ℝ ∞ A.symm A.target)
    (htime : ∀ p ∈ A.source, (A p).1 = p.1)
    (hA0source : (0,0) ∈ A.source) (hA0 : A (0,0) = (0,0))
    (hraw : ∀ p ∈ A.source, p.2 ∈ (R.plane p.1).source ∧ (A p).2 = R.plane p.1 p.2) :
    Nonempty (Coordinates R θ) := by
  classical
  obtain ⟨εP,b,hεP,hb,e,Ψ,K,he0,hK,_,hΨ,hΨi,hΨ0,hΨfix,hPtrack,hPend⟩ :=
    CommonPlaneChart.exists_common_chart_from_core R.plane
      (R.plane_smooth 0).1 (R.plane_smooth 0).2 A hA hAi htime hA0source hA0 hraw
      univ isOpen_univ (mem_univ _)
  obtain ⟨B,hB,hBi,hBtime,hB0source,hB0,hBraw⟩ := exists_model_source_spacetime_cores R
  obtain ⟨d,hd,support,hSupportFormula,hSupportDisj,εS,hεS,rS,hrS,ρ,hρ,hρi,hρ0,hρfix,hStrack⟩ :=
    exists_global_inverse_chart_straightening θ hθ B hB hBi hBtime hB0source hB0
  obtain ⟨εArc,hεArc,rArc,hrArc,_,hArcNear⟩ := normal_form_source_arcs_nearby R θ hθ
  obtain ⟨oldArcs,hOldDisj,hOld⟩ := hArcNear 0 (by simpa using hεArc)
  have hBtarget0 : ∀ i, (0,0) ∈ (B i).target :=
    fun i => (hB0 i) ▸ (B i).map_source (hB0source i)
  have hBInv0 : ∀ i, (B i).symm (0,0) = (0,0) := by
    intro i
    simpa only [hB0 i] using (B i).left_inv (hB0source i)
  have hNear : ∀ᶠ p : Source in 𝓝 (0,0), ∀ i,
      ‖branchGerm γ₀ γ₁ i ((B i).symm p)‖ ≤ b := by
    apply Filter.eventually_all.mpr
    intro i
    have hγ : ContDiff ℝ ∞ (branchGerm γ₀ γ₁ i) := by
      fin_cases i
      · exact h₀
      · exact h₁
    have hγ0 : branchGerm γ₀ γ₁ i (0,0) = 0 := by
      fin_cases i
      · exact hz₀
      · exact hz₁
    have hc : ContinuousAt (fun p : Source => branchGerm γ₀ γ₁ i ((B i).symm p)) (0,0) :=
      hγ.continuous.continuousAt.comp ((B i).continuousAt_symm (hBtarget0 i))
    have ht : Tendsto (fun p : Source => branchGerm γ₀ γ₁ i ((B i).symm p))
        (𝓝 ((0,0) : Source)) (𝓝 (0 : Plane)) := by
      simpa only [hBInv0 i,hγ0] using hc.tendsto
    simpa using ht.eventually (Metric.closedBall_mem_nhds (0 : Plane) hb)
  obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let δ : ℝ := min (εP/2) (min (εS/2) (η/2))
  let r : ℝ := min (rS/2) (min (rArc/2) (η/40))
  have hδ : 0 < δ := lt_min (half_pos hεP) (lt_min (half_pos hεS) (half_pos hη))
  have hr : 0 < r := lt_min (half_pos hrS) (lt_min (half_pos hrArc) (by positivity))
  have hrSbound : r ≤ rS/2 := min_le_left _ _
  have hrArcBound : r ≤ rArc/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrη : r ≤ η/40 := (min_le_right _ _).trans (min_le_right _ _)
  let κ : ℝ := r/rArc
  have hκ : 0 < κ := div_pos hr hrArc
  have hκHalf : κ ≤ 1/2 := (div_le_iff₀ hrArc).mpr (by nlinarith)
  have hκ1 : κ ≤ 1 := hκHalf.trans (by norm_num)
  let arcs : Fin 2 → Reidemeister.SourceArc := fun i => shrinkSourceArc (oldArcs i) κ hκ hκ1
  have hArcDisj : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target :=
    fun i j hij => (hOldDisj i j hij).mono
      (shrinkSourceArc_target_subset (oldArcs i) κ hκ hκ1)
      (shrinkSourceArc_target_subset (oldArcs j) κ hκ hκ1)
  have hκInside : ∀ s : ℝ, |s| ≤ 10 → |κ*s| < 10 := by
    intro s hs
    rw [abs_mul,abs_of_pos hκ]
    have hle : κ*|s| ≤ 5 := by nlinarith [abs_nonneg s]
    linarith
  have hArcFormula : ∀ i s, |s| ≤ 10 →
      (arcs i).chart s = Circle.exp (θ i+sourceOffset R i 0 (r*s)) := by
    intro i s hs
    have ho := (hOld i (κ*s) (abs_lt.mp (hκInside s hs))).1
    change (oldArcs i).chart (κ*s) = _
    simpa only [κ,rescale_product rArc r s hrArc.ne',sourceOffset] using ho
  refine ⟨{
    e := e
    Ψ := Ψ
    ρ := ρ
    arcs := arcs
    supportArcs := support
    K := K
    δ := δ
    r := r
    b := b
    δ_pos := hδ
    r_pos := hr
    b_pos := hb
    e_zero := he0
    K_compact := hK
    plane_smooth := hΨ
    plane_inverse_smooth := hΨi
    plane_zero := hΨ0
    plane_fixed := hΨfix
    plane_endpoint := hPend
    source_smooth := hρ
    source_inverse_smooth := hρi
    source_zero := hρ0
    source_fixed := hρfix
    support_disjoint := hSupportDisj
    arcs_disjoint := hArcDisj
    arcs_formula := hArcFormula
    closed_model := ?_ }⟩
  intro i t s ht hs
  have htP : |t| < εP := by
    have hδP : δ ≤ εP/2 := min_le_left _ _
    nlinarith
  have htS : |t| < εS := by
    have hδS : δ ≤ εS/2 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  let u : ℝ := (r/rS)*s
  have hu : |u| < 10 := by
    dsimp [u]
    rw [abs_mul,abs_of_pos (div_pos hr hrS)]
    have hhalf : r/rS ≤ 1/2 := (div_le_iff₀ hrS).mpr (by nlinarith)
    nlinarith [abs_nonneg s]
  obtain ⟨hTarget0,hTarget,_,_,hTransport⟩ := hStrack i t u htS hu
  have hq : rS*u = r*s := rescale_product rS r s hrS.ne'
  rw [hq] at hTarget0 hTarget hTransport
  obtain ⟨hRawTarget0,hRawSource0,hPair0,_,_⟩ := hBraw i (0,r*s) hTarget0
  obtain ⟨hRawTarget,hRawSource,hPair,hPlane,hModel⟩ := hBraw i (t,r*s) hTarget
  have hNorm : ‖branchGerm γ₀ γ₁ i ((B i).symm (t,r*s))‖ ≤ b := by
    apply hBall ?_ i
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    apply max_lt
    · have hδη : δ ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    · rw [abs_mul,abs_of_pos hr]
      have hcoord : r*|s| ≤ η/4 := by nlinarith [abs_nonneg s]
      nlinarith
  have hNormRaw : ‖coordinateBranch R i t (r*s)‖ ≤ b := by
    simpa only [hPair,coordinateBranch,sourceOffset] using hNorm
  have hP := hPtrack t htP (coordinateBranch R i t (r*s)) hNormRaw
  have hModelRaw : R.plane t (coordinateBranch R i t (r*s)) = rawModel R.scale t i (r*s) := hModel
  have hModelTarget : rawModel R.scale t i (r*s) ∈ (R.plane t).target :=
    hModelRaw ▸ (R.plane t).map_source hPlane
  have hTransportRaw : ρ t ((arcs i).chart s) = Circle.exp (θ i+sourceOffset R i t (r*s)) := by
    rw [hArcFormula i s hs]
    simpa only [hPair0,hPair,sourceOffset] using hTransport
  exact ⟨hRawTarget,hRawSource,hPlane,hModelTarget,hModelRaw,hNormRaw,hTransportRaw,
    hP.2.2.trans (congrArg e hModelRaw)⟩


/-- The two constructed fixed source arcs pass through their actual central
Circle nodes. This follows from the actual zero-time raw inverse identities. -/
theorem Coordinates.arcs_center {γ₀ γ₁ : Source → Plane} {R : BranchNormalForm γ₀ γ₁}
    {θ : Fin 2 → ℝ} (C : Coordinates R θ) (i : Fin 2) :
    (C.arcs i).chart 0 = Circle.exp (θ i) := by
  have hCommonInv0 : R.commonSource.symm 0 = 0 := by
    simpa only [R.common_zero] using R.commonSource.left_inv R.common_origin
  have hRawInv0 : (branchSource R i 0).symm 0 = 0 := by
    fin_cases i
    · simpa [branchSource,R.source₀_zero] using (R.source₀ 0).left_inv R.source₀_origin
    · simpa [branchSource,R.source₁_zero] using (R.source₁ 0).left_inv R.source₁_origin
  rw [C.arcs_formula i 0 (by norm_num)]
  simp only [sourceOffset,mul_zero,hCommonInv0,hRawInv0,add_zero]

/-- Direct actual GoodTests RII data give coherent source/plane coordinates
from one chosen R. On the full closed small time/source box, reparametrizing
by the constructed global Circle family and then applying the constructed
supported physical plane family gives the exact same fixed-chart polynomial.
This does not assert cutoff insertion, shared exterior, or a fixed RII move. -/
theorem generic_rii_common_coordinates {H : Homotopy}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hg : GoodTests H a) (x : AngleConfig 2) (hx : x ∈ domain 2)
    (hz : test riiTest H (a,x) = 0) :
    ∃ (R : BranchNormalForm (localBranch H a x 0) (localBranch H a x 1))
      (C : Coordinates R x.2),
      (∀ i, (C.arcs i).chart 0 = Circle.exp (x.2 i)) ∧
      ∀ i t s, |t| ≤ C.δ → |s| ≤ 10 →
        let z := planeFamily H a (x.1+t) (C.ρ t ((C.arcs i).chart s)) - eventPoint H a x
        z ∈ (R.plane t).source ∧
        R.plane t z = rawModel R.scale t i (C.r*s) ∧
        ‖z‖ ≤ C.b ∧
        C.Ψ t z = C.e (rawModel R.scale t i (C.r*s)) ∧
        C.e.symm (C.Ψ t z) = rawModel R.scale t i (C.r*s) := by
  obtain ⟨R,g,A,hgSmooth,hg0,hAf,hA0source,hA0,hA,hAi,hraw,hrawi,hBranches⟩ :=
    TangencyPlaneCore.generic_rii_plane_core hH hg x hx hz
  have htime : ∀ p ∈ A.source, (A p).1 = p.1 := by
    intro p hp
    rw [hAf]
  have hraw' : ∀ p ∈ A.source, p.2 ∈ (R.plane p.1).source ∧ (A p).2 = R.plane p.1 p.2 := by
    intro p hp
    exact ⟨(hraw p hp).1,(congrArg Prod.snd (hAf p)).trans (hraw p hp).2⟩
  have hz₀ : localBranch H a x 0 (0,0) = 0 := by simp [localBranch,eventPoint]
  have hz₁ : localBranch H a x 1 (0,0) = 0 := by
    have hp : pairValue (jets H (a,x)) = 0 := congrArg Prod.fst hz
    have he : planeFamily H a x.1 (Circle.exp (x.2 0)) =
        planeFamily H a x.1 (Circle.exp (x.2 1)) := sub_eq_zero.mp hp
    simp [localBranch,eventPoint,he]
  obtain ⟨C⟩ := exists_coordinates_from_plane_core
    (localBranch_contDiff hH a x 0) (localBranch_contDiff hH a x 1) hz₀ hz₁ R x.2 hx.2
    A hA hAi htime hA0source hA0 hraw'
  refine ⟨R,C,C.arcs_center,?_⟩
  intro i t s ht hs
  obtain ⟨hTarget,hSource,hPlane,hModelTarget,hModel,hNorm,hTransport,hImage⟩ := C.closed_model i t s ht hs
  have hActual : coordinateBranch R i t (C.r*s) =
      planeFamily H a (x.1+t) (C.ρ t ((C.arcs i).chart s)) - eventPoint H a x := by
    rw [hTransport]
    fin_cases i <;> rfl
  have hImageActual : C.Ψ t
      (planeFamily H a (x.1+t) (C.ρ t ((C.arcs i).chart s)) - eventPoint H a x) =
      C.e (rawModel R.scale t i (C.r*s)) := hActual ▸ hImage
  refine ⟨hActual ▸ hPlane,hActual ▸ hModel,hActual ▸ hNorm,hImageActual,?_⟩
  rw [hImageActual,C.e.symm_apply_apply]
end KnotHolonomy.Unknotting.DiagramEquivalence.CommonTangencyCoordinates