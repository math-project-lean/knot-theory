import KnotHolonomy.Geometry.ImmersedDiskFiniteness
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3000000
open Set Function Filter
open scoped Topology ContDiff Matrix
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.ImmersedDiskFiniteness
open KnotHolonomy.Topology.CompactDoublePoints

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskCrossSheetRootsPersist

variable {K : Representative}

local notation "Pair" => E2 × E2
local notation "Ordered" d => {p // p ∈ orderedDoublePairs (closedDiskMap (ImmersedDisk.map d))}

/-- The determinant uses the original two first-sheet directions and the two
second-sheet directions, in exactly the order of the actual zero-time readback. -/
private def actualPushOffDeterminant (d : E2 → E4) (G : ℝ → E2 → E4)
    (t : ℝ) (y : Pair) : ℝ :=
  Matrix.det (fun i j =>
    (![fderiv ℝ (fun u : Pair => d u.1 - G t u.2) y (basis2 0,0),
       fderiv ℝ (fun u : Pair => d u.1 - G t u.2) y (basis2 1,0),
       fderiv ℝ (fun u : Pair => d u.1 - G t u.2) y (0,basis2 0),
       fderiv ℝ (fun u : Pair => d u.1 - G t u.2) y (0,basis2 1)] :
        Fin 4 → E4) j i)

private def jointDifference (d : E2 → E4) (G : ℝ → E2 → E4) (a : ℝ × Pair) : E4 :=
  d a.2.1 - G a.1 a.2.2

private theorem jointDifference_smooth (d : ImmersedDisk K) (G : ℝ → E2 → E4)
    (p : Pair) (hG : ContDiffAt ℝ ∞ (fun a : ℝ × E2 => G a.1 a.2) (0,p.2)) :
    ContDiffAt ℝ ∞ (jointDifference d.map G) (0,p) := by
  have hL : ContDiff ℝ ∞ (fun a : ℝ × Pair => a.2.1) := contDiff_fst.comp contDiff_snd
  have hR : ContDiff ℝ ∞ (fun a : ℝ × Pair => (a.1,a.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hR' : ContDiffAt ℝ ∞ (fun a : ℝ × Pair => G a.1 a.2.2) (0,p) := by
    have hh := ContDiffAt.comp (f := fun a : ℝ × Pair => (a.1,a.2.2))
      (g := fun a : ℝ × E2 => G a.1 a.2) (0,p) hG hR.contDiffAt
    exact hh
  exact (d.smooth.comp hL).contDiffAt.sub hR'

private theorem orderedInterior (d : ImmersedDisk K) (p : Ordered d) :
    (closedPairCoe p.1).1 ∈ interiorD2 ∧ (closedPairCoe p.1).2 ∈ interiorD2 ∧
      (closedPairCoe p.1).1 ≠ (closedPairCoe p.1).2 := by
  have hne : (p.1.1 : E2) ≠ (p.1.2 : E2) := fun h => p.2.1 (Subtype.ext h)
  obtain ⟨hy,hz⟩ := distinct_coincident_closed_points_interior K d.map d.boundary_eq
    d.interior_mem p.1.1 p.1.2 p.1.1.2 p.1.2.2 hne p.2.2
  exact ⟨hy,hz,hne⟩

private theorem jointDerivative_spatial (d : ImmersedDisk K)
    (G : ℝ → E2 → E4) (hzero : G 0 = d.map) (p : Pair)
    (hs : ContDiffAt ℝ ∞ (jointDifference d.map G) (0,p)) (u : Pair) :
    fderiv ℝ (jointDifference d.map G) (0,p) (0,u) =
      differenceDerivative d.map p.1 p.2 u := by
  have hb := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) p)
  have hJ := (hs.differentiableAt (by simp)).hasFDerivAt
  have heq : jointDifference d.map G ∘ Prod.mk (0 : ℝ) = pairDifference d.map := by
    funext v
    simp only [Function.comp_apply, jointDifference, hzero, pairDifference]
  have hc := hJ.comp p hb
  rw [heq] at hc
  have hh := hc.unique (pairDifference_hasStrictFDerivAt d.map d.smooth p.1 p.2).hasFDerivAt
  exact congrArg (fun a : Pair →L[ℝ] E4 => a u) hh

private theorem jointStrictEquiv (d : ImmersedDisk K) (G : ℝ → E2 → E4)
    (hzero : G 0 = d.map) (p : Pair)
    (hs : ContDiffAt ℝ ∞ (jointDifference d.map G) (0,p))
    (hdet : doublePointDeterminant d.map p.1 p.2 ≠ 0) :
    ∃ A : (ℝ × Pair) ≃L[ℝ] (ℝ × E4),
      HasStrictFDerivAt (fun a : ℝ × Pair => (a.1,jointDifference d.map G a))
        (A : (ℝ × Pair) →L[ℝ] (ℝ × E4)) (0,p) := by
  let L := fderiv ℝ (jointDifference d.map G) (0,p)
  let B := (ContinuousLinearMap.fst ℝ ℝ Pair).prod L
  have hBij := differenceDerivative_bijective d.map p.1 p.2 hdet
  have hSpatial : ∀ u : Pair, L (0,u) = differenceDerivative d.map p.1 p.2 u :=
    jointDerivative_spatial d G hzero p hs
  have hBijB : Bijective B := by
    constructor
    · apply (injective_iff_map_eq_zero B).2
      rintro ⟨s,u⟩ hz
      have h₁ : s = 0 := congrArg Prod.fst hz
      subst s
      have h₂ : L (0,u) = 0 := congrArg Prod.snd hz
      rw [hSpatial] at h₂
      have hu : u = 0 := hBij.1 (h₂.trans (map_zero _).symm)
      simp [hu]
    · rintro ⟨s,b⟩
      obtain ⟨u,hu⟩ := hBij.2 (b - L (s,0))
      refine ⟨(s,u), Prod.ext rfl ?_⟩
      change L (s,u) = b
      calc
        L (s,u) = L ((s,0) + (0,u)) := by simp
        _ = b := by rw [map_add,hSpatial,hu]; abel
  let A := (LinearEquiv.ofBijective B.toLinearMap hBijB).toContinuousLinearEquiv
  exact ⟨A, hasStrictFDerivAt_fst.prodMk (hs.hasStrictFDerivAt (by simp))⟩

private theorem alongBranch_det_continuous (d : ImmersedDisk K)
    (G : ℝ → E2 → E4) (p : Pair)
    (hs : ContDiffAt ℝ ∞ (jointDifference d.map G) (0,p))
    (r : ℝ → Pair) (hr0 : r 0 = p) (hr : ContinuousAt r 0) :
    ContinuousAt (fun t => actualPushOffDeterminant d.map G t (r t)) 0 := by
  let a : ℝ → ℝ × Pair := fun t => (t,r t)
  have ha : ContinuousAt a 0 := continuousAt_id.prodMk hr
  have ha0 : a 0 = (0,p) := Prod.ext rfl hr0
  have hc : ContinuousAt (fderiv ℝ (jointDifference d.map G)) (0,p) :=
    hs.continuousAt_fderiv (by simp)
  have hc' : ContinuousAt (fun t => fderiv ℝ (jointDifference d.map G) (a t)) 0 :=
    (ha0 ▸ hc : ContinuousAt (fderiv ℝ (jointDifference d.map G)) (a 0)).comp ha
  let e : Fin 4 → Pair := ![(basis2 0,0),(basis2 1,0),(0,basis2 0),(0,basis2 1)]
  let M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t i j =>
    fderiv ℝ (jointDifference d.map G) (a t) (0,e j) i
  have hM : ContinuousAt M 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (PiLp.continuous_apply 2 _ i).continuousAt.comp
      ((ContinuousLinearMap.apply ℝ E4 ((0,e j) : ℝ × Pair)).continuous.continuousAt.comp hc')
  have hdet : ContinuousAt (fun t => (M t).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp hM
  have hs₁ : ContDiffAt ℝ 1 (jointDifference d.map G) (0,p) := hs.of_le (by simp)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 (jointDifference d.map G) (a t) := by
    apply ha.eventually
    rw [ha0]
    exact hs₁.eventually (by norm_num)
  apply hdet.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  have hcol (u : Pair) :
      fderiv ℝ (fun v : Pair => d.map v.1 - G t v.2) (r t) u =
        fderiv ℝ (jointDifference d.map G) (a t) (0,u) := by
    have hb := (hasFDerivAt_const (𝕜 := ℝ) t (r t)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (r t))
    have hc₁ := ((ht.differentiableAt (by norm_num)).hasFDerivAt).comp (r t) hb
    exact congrArg (fun l : Pair →L[ℝ] E4 => l u) hc₁.fderiv
  unfold actualPushOffDeterminant
  congr 1
  ext i j
  fin_cases j <;> exact congrArg (fun v : E4 => v i) (hcol _)

private theorem branchAtPair (d : ImmersedDisk K) (G : ℝ → E2 → E4)
    (hzero : G 0 = d.map) (p : Ordered d)
    (hG : ContDiffAt ℝ ∞ (fun a : ℝ × E2 => G a.1 a.2) (0,(closedPairCoe p.1).2))
    (hdet0 : ∀ y : Pair, actualPushOffDeterminant d.map G 0 y =
      doublePointDeterminant d.map y.1 y.2)
    (V : Set Pair) (hV : IsOpen V) (hpV : closedPairCoe p.1 ∈ V) :
    ∃ U : Set Pair, IsOpen U ∧ closedPairCoe p.1 ∈ U ∧ U ⊆ V ∧
      (∀ y ∈ U, y.1 ∈ interiorD2 ∧ y.2 ∈ interiorD2 ∧ y.1 ≠ y.2) ∧
      ∃ r : ℝ → Pair, r 0 = closedPairCoe p.1 ∧ ContinuousAt r 0 ∧
        ∀ᶠ t : ℝ in 𝓝 0, r t ∈ U ∧
          (∀ y ∈ U, d.map y.1 = G t y.2 ↔ y = r t) ∧
          0 < actualPushOffDeterminant d.map G t (r t) *
            doublePointDeterminant d.map p.1.1 p.1.2 := by
  let q := closedPairCoe p.1
  obtain ⟨hq₁,hq₂,hqne⟩ := orderedInterior d p
  have hd : doublePointDeterminant d.map q.1 q.2 ≠ 0 :=
    d.transverse q.1 hq₁ q.2 hq₂ hqne p.2.2
  have hJ := jointDifference_smooth d G q hG
  let H : ℝ × Pair → ℝ × E4 := fun x => (x.1,jointDifference d.map G x)
  obtain ⟨A,hA⟩ := jointStrictEquiv d G hzero q hJ hd
  change HasStrictFDerivAt H (A : (ℝ × Pair) →L[ℝ] (ℝ × E4)) (0,q) at hA
  let e := hA.toOpenPartialHomeomorph H
  have hs0 : (0,q) ∈ e.source := hA.mem_toOpenPartialHomeomorph_source
  have hH0 : H (0,q) = (0,0) := Prod.ext rfl (by
    change d.map q.1 - G 0 q.2 = 0
    rw [hzero]; exact sub_eq_zero.mpr p.2.2)
  have ht0 : (0,0) ∈ e.target := hH0 ▸ hA.image_mem_toOpenPartialHomeomorph_target
  let E := interiorD2 ×ˢ interiorD2 ∩ {y : Pair | y.1 ≠ y.2}
  have hE : IsOpen E := (Metric.isOpen_ball.prod Metric.isOpen_ball).inter
    (isOpen_ne_fun continuous_fst continuous_snd)
  have hqE : q ∈ E := ⟨⟨hq₁,hq₂⟩,hqne⟩
  obtain ⟨ρ,hρ,hρs⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds hs0)
  let U := Metric.ball q ρ ∩ V ∩ E
  have hU : IsOpen U := (Metric.isOpen_ball.inter hV).inter hE
  have hqU : q ∈ U := ⟨⟨Metric.mem_ball_self hρ,hpV⟩,hqE⟩
  let k : ℝ → ℝ × Pair := fun t => e.symm (t,0)
  let r : ℝ → Pair := fun t => (k t).2
  have hk0 : k 0 = (0,q) := by
    change e.symm (0,0) = (0,q)
    rw [← hH0]
    exact e.left_inv hs0
  have hinput : Continuous (fun t : ℝ => (t,(0 : E4))) :=
    continuous_id.prodMk continuous_const
  have hk : ContinuousAt k 0 := ContinuousAt.comp (f := fun t : ℝ => (t,(0 : E4)))
    (g := e.symm) (x := (0 : ℝ)) (e.continuousAt_symm ht0) hinput.continuousAt
  have hr0 : r 0 = q := congrArg Prod.snd hk0
  have hr : ContinuousAt r 0 := continuous_snd.continuousAt.comp hk
  have hknear : ∀ᶠ t : ℝ in 𝓝 0, (t,(0 : E4)) ∈ e.target :=
    hinput.continuousAt.eventually (e.open_target.mem_nhds ht0)
  have hRnear : ∀ᶠ t : ℝ in 𝓝 0, r t ∈ U :=
    hr.eventually (hr0.symm ▸ hU.mem_nhds hqU)
  have hTnear : ∀ᶠ t : ℝ in 𝓝 0, |t| < ρ :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  have hDD := (alongBranch_det_continuous d G q hJ r hr0 hr).mul
    (continuousAt_const (y := doublePointDeterminant d.map q.1 q.2))
  have hpos0 : 0 < actualPushOffDeterminant d.map G 0 (r 0) *
      doublePointDeterminant d.map q.1 q.2 := by
    rw [hr0,hdet0]
    exact mul_self_pos.mpr hd
  have hsign : ∀ᶠ t : ℝ in 𝓝 0,
      0 < actualPushOffDeterminant d.map G t (r t) * doublePointDeterminant d.map q.1 q.2 :=
    continuousAt_const.eventually_lt hDD hpos0
  refine ⟨U,hU,hqU,fun y hy => hy.1.2,fun y hy => ⟨hy.2.1.1,hy.2.1.2,hy.2.2⟩,
    r,hr0,hr,?_⟩
  filter_upwards [hknear,hRnear,hTnear,hsign] with t ht htU htρ htSign
  have hkH : H (k t) = (t,0) := e.right_inv ht
  have hfirst := congrArg (fun z : ℝ × E4 => z.1) hkH
  have hkPair : k t = (t,r t) := Prod.ext hfirst rfl
  rw [hkPair] at hkH
  have hroot : d.map (r t).1 = G t (r t).2 := sub_eq_zero.mp (congrArg Prod.snd hkH)
  refine ⟨htU,?_,htSign⟩
  intro y hy
  constructor
  · intro heq
    have hsource : (t,y) ∈ e.source := hρs (by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
      exact ⟨htρ,Metric.mem_ball.mp hy.1.1⟩)
    have hleft : H (t,y) = (t,0) := by
      change (t,d.map y.1 - G t y.2) = (t,0)
      rw [sub_eq_zero.mpr heq]
    have heval := hleft.trans hkH.symm
    have hks : (t,r t) ∈ e.source := hkPair ▸ e.map_target ht
    exact congrArg Prod.snd (e.injOn hsource hks heval)
  · rintro rfl
    exact hroot

private theorem separatedAmbientCenters {I : Type} [Finite I]
    (c : I → Pair) (hc : Injective c) :
    ∃ V : I → Set Pair, (∀ i, IsOpen (V i) ∧ c i ∈ V i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  have localRadius (i : I) : ∃ ρ > (0 : ℝ),
      ∀ j, i ≠ j → 3 * ρ < dist (c i) (c j) := by
    have hn : ∀ᶠ x : ℝ in 𝓝 0, ∀ j, i ≠ j → 3 * x < dist (c i) (c j) := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
      · have h0 : (0 : ℝ) < dist (c i) (c j) :=
          dist_pos.mpr (fun h => hij (hc h))
        have hC : Continuous (fun x : ℝ => 3 * x) := continuous_const.mul continuous_id
        exact (hC.continuousAt.eventually_lt continuousAt_const (by simpa using h0)).mono
          (fun _ h _ => h)
    obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp hn
    refine ⟨a/2,half_pos ha,hball ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos ha)]
    exact half_lt_self ha
  choose r hr hdist using localRadius
  refine ⟨fun i => Metric.ball (c i) (r i),
    fun i => ⟨Metric.isOpen_ball,Metric.mem_ball_self (hr i)⟩,?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi := Metric.mem_ball.mp hxi
  have hj := Metric.mem_ball.mp hxj
  have htri := dist_triangle (c i) x (c j)
  rw [dist_comm (c i) x] at htri
  have h₁ := hdist i j hij
  have h₂ := hdist j i hij.symm
  rw [dist_comm (c j) (c i)] at h₂
  linarith only [hi,hj,htri,h₁,h₂,hr i]

/-- Each ordered original double pair has exactly one persisting, transverse,
same-sign collision. The closed-disk collision set at every sufficiently small
positive time is precisely the set of those roots, with no repetitions. -/
theorem the_actual_cross_sheet_roots_persist_exhaustively
    (d : ImmersedDisk K) (G : ℝ → E2 → E4) (ε : ℝ) (_hε : 0 < ε)
    (_hzero : G 0 = d.map)
    (_hG : ∀ z ∈ closedD2, ContDiffAt ℝ ∞ (fun a : ℝ × E2 => G a.1 a.2) (0,z))
    (_hdet0 : ∀ y : E2 × E2,
      (fun (t : ℝ) (y : E2 × E2) =>
           Matrix.det (fun i j =>
           (![fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (basis2 0,0),
              fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (basis2 1,0),
              fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (0,basis2 0),
              fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (0,basis2 1)] :
               Fin 4 → E4) j i)) 0 y =
        doublePointDeterminant d.map y.1 y.2)
    (_hFinite : (orderedDoublePairs (closedDiskMap d.map)).Finite)
    (_hLocal : ∀ U : Set (E2 × E2), IsOpen U →
      (∀ p ∈ orderedDoublePairs (closedDiskMap d.map), closedPairCoe p ∈ U) →
      ∃ α > (0 : ℝ), α ≤ ε ∧ ∀ t : ℝ, 0 < t → t < α →
        ∀ y ∈ closedD2, ∀ z ∈ closedD2, d.map y = G t z → (y,z) ∈ U) :
    let I := {p // p ∈ orderedDoublePairs (closedDiskMap d.map)}
    let Det := fun (t : ℝ) (y : E2 × E2) =>
        Matrix.det (fun i j =>
        (![fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (basis2 0,0),
           fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (basis2 1,0),
           fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (0,basis2 0),
           fderiv ℝ (fun u : (E2 × E2) => d.map u.1 - G t u.2) y (0,basis2 1)] :
            Fin 4 → E4) j i)
    ∃ η > (0 : ℝ), η ≤ ε ∧
      (∀ i : I, Det 0 (closedPairCoe i.1) = Det 0 (Prod.swap (closedPairCoe i.1))) ∧
      ∃ (U : I → Set (E2 × E2)) (r : I → ℝ → E2 × E2),
        Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ i, IsOpen (U i) ∧ closedPairCoe i.1 ∈ U i ∧ r i 0 = closedPairCoe i.1 ∧
          ContinuousAt (r i) 0 ∧ ∀ y ∈ U i,
            y.1 ∈ interiorD2 ∧ y.2 ∈ interiorD2 ∧ y.1 ≠ y.2) ∧
        ∀ t : ℝ, 0 < t → t < η →
          (∀ i, r i t ∈ U i ∧
            (∀ y ∈ U i, d.map y.1 = G t y.2 ↔ y = r i t) ∧
            0 < Det t (r i t) *
              doublePointDeterminant d.map i.1.1 i.1.2) ∧
          let C := {y : E2 × E2 // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2}
          ∃ e : I ≃ C,
            (∀ i, (e i).1 = r i t) ∧
            (∑ᶠ y : C, if 0 < Det t y.1 then (1 : ℤ) else -1) =
              ∑ᶠ i : I, if 0 < doublePointDeterminant d.map i.1.1 i.1.2 then (1 : ℤ) else -1 := by
  classical
  let I := {p // p ∈ orderedDoublePairs (closedDiskMap d.map)}
  let c : I → Pair := fun i => closedPairCoe i.1
  have : Finite I := _hFinite.to_subtype
  have hc : Injective c := fun _ _ h => Subtype.ext
    (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  obtain ⟨V,hV,hVdisj⟩ := separatedAmbientCenters c hc
  have branches (i : I) := branchAtPair d G _hzero i (_hG i.1.2 i.1.2.2)
    _hdet0 (V i) (hV i).1 (hV i).2
  choose U hU hcU hUV hInt r hr0 hrc hR using branches
  have hdisj : Pairwise (fun i j => Disjoint (U i) (U j)) := fun i j h =>
    (hVdisj h).mono (hUV i) (hUV j)
  obtain ⟨α,hα,hαε,hLoc⟩ := _hLocal (⋃ i, U i) (isOpen_iUnion hU)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hcU ⟨p,hp⟩⟩)
  have hnear := Filter.eventually_all.mpr hR
  obtain ⟨β,hβ,hBall⟩ := Metric.mem_nhds_iff.mp hnear
  have hsSwap (i : I) :
      actualPushOffDeterminant d.map G 0 (c i) =
        actualPushOffDeterminant d.map G 0 (Prod.swap (c i)) := by
    have hsame (y : Pair) : actualPushOffDeterminant d.map G 0 y =
        doublePointDeterminant d.map y.1 y.2 := _hdet0 y
    rw [hsame,hsame]
    exact doublePointDeterminant_swap d.map i.1.1 i.1.2
  refine ⟨min α β,lt_min hα hβ,(min_le_left _ _).trans hαε,hsSwap,U,r,hdisj,
    fun i => ⟨hU i,hcU i,hr0 i,hrc i,hInt i⟩,?_⟩
  intro t ht htη
  have htβ : t ∈ Metric.ball (0 : ℝ) β := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htη.trans_le (min_le_right _ _)
  have hroot := hBall htβ
  refine ⟨hroot,?_⟩
  let C := {y : Pair // y.1 ∈ closedD2 ∧ y.2 ∈ closedD2 ∧ d.map y.1 = G t y.2}
  have hClosed {x : E2} (hx : x ∈ interiorD2) : x ∈ closedD2 :=
    interiorD2_subset_closedD2 hx
  let f : I → C := fun i => ⟨r i t, hClosed (hInt i _ (hroot i).1).1,
    hClosed (hInt i _ (hroot i).1).2.1, ((hroot i).2.1 _ (hroot i).1).mpr rfl⟩
  have hBij : Bijective f := by
    constructor
    · intro i j hij
      by_contra! hne
      have hval : r i t = r j t := congrArg Subtype.val hij
      exact Set.disjoint_left.mp (hdisj hne) (hroot i).1 (hval.symm ▸ (hroot j).1)
    · intro y
      obtain ⟨i,hi⟩ := mem_iUnion.mp
        (hLoc t ht (htη.trans_le (min_le_left _ _)) y.1.1 y.2.1 y.1.2 y.2.2.1 y.2.2.2)
      exact ⟨i, Subtype.ext (((hroot i).2.1 y.1 hi).mp y.2.2.2).symm⟩
  let e := Equiv.ofBijective f hBij
  refine ⟨e,fun _ => rfl,?_⟩
  apply finsum_eq_of_bijective e.symm e.symm.bijective
  intro y
  let i := e.symm y
  have hy : (e i).1 = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
  change r i t = y.1 at hy
  have hp := (hroot i).2.2
  rw [hy] at hp
  change (if 0 < actualPushOffDeterminant d.map G t y.1 then (1 : ℤ) else -1) =
    if 0 < doublePointDeterminant d.map i.1.1 i.1.2 then (1 : ℤ) else -1
  rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · simp [not_lt_of_ge h₁.le,not_lt_of_ge h₂.le]

end KnotHolonomy.ProofExecution20261113.OriginalDiskCrossSheetRootsPersist
