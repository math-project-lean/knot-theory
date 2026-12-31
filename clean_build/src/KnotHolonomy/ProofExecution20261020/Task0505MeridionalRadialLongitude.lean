import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarMeridianIdentification
import KnotHolonomy.Family.KnotTubeMap
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-! Actual inner radial/longitude homotopy with the original based whisker. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff
open Set Topology Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude

private def radialCircle (K : Representative) (r : ℝ) (hr : 0 < r)
    (hrR : r < tubeRadius K) (s : Circle) : C(Circle, Complement K) :=
  ⟨radialMeridianCircleMap K r hr hrR s,
    (radialMeridianCircleMap K r hr hrR s).contMDiff.continuous⟩

private def radialHomotopy (K : Representative) (r : ℝ) (hr : 0 < r)
    (hle : r ≤ collarBaseRadius K) (s : Circle) :
    ContinuousMap.Homotopy
      (radialCircle K (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1)
      (radialCircle K r hr (hle.trans_lt (collarBaseRadius_lt_tube K)) s) := by
  let r0 := collarBaseRadius K
  have hrr0 : r ≤ r0 := hle
  have hr0R : r0 < tubeRadius K := collarBaseRadius_lt_tube K
  let R : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * r0 + (t : ℝ) * r
  let S : unitInterval → Circle := fun t => Circle.exp ((t : ℝ) * Complex.arg (s : ℂ))
  have hRlo (t : unitInterval) : r ≤ R t := by
    have hp := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hrr0)
    dsimp only [R]
    nlinarith only [hp]
  have hRhi (t : unitInterval) : R t ≤ r0 := by
    have hp := mul_nonneg t.property.1 (sub_nonneg.mpr hrr0)
    dsimp only [R]
    nlinarith only [hp]
  have hRpos (t : unitInterval) : 0 < R t := lt_of_lt_of_le hr (hRlo t)
  have hRtube (t : unitInterval) : R t < tubeRadius K :=
    lt_of_le_of_lt (hRhi t) hr0R
  have ht : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  have hone : Continuous (fun _ : unitInterval => (1 : ℝ)) := continuous_const
  have hr0c : Continuous (fun _ : unitInterval => r0) := continuous_const
  have hrc : Continuous (fun _ : unitInterval => r) := continuous_const
  have harg : Continuous (fun _ : unitInterval => Complex.arg (s : ℂ)) := continuous_const
  have hR : Continuous R := ((hone.sub ht).mul hr0c).add (ht.mul hrc)
  have hS : Continuous S := Circle.exp.continuous.comp (ht.mul harg)
  have hcoords : Continuous circleCoordinates := circleCoordinates_contMDiff.continuous
  have hnormal : Continuous (fun x : unitInterval × Circle =>
      R x.1 • circleCoordinates x.2) :=
    (hR.comp continuous_fst).smul (hcoords.comp continuous_snd)
  have hsource : Continuous (fun x : unitInterval × Circle =>
      radialSource (R x.1) (S x.1, x.2)) := by
    simpa only [radialSource, Function.comp_def] using (hS.comp continuous_fst).prodMk hnormal
  have htube : Continuous (fun x : unitInterval × Circle =>
      tubeMap K (radialSource (R x.1) (S x.1, x.2))) :=
    (tubeMap_contMDiff K).continuous.comp hsource
  let Hfun : unitInterval × Circle → Complement K := fun x =>
    radialTubePoint K (R x.1) (hRpos x.1) (hRtube x.1) (S x.1, x.2)
  have hH : Continuous Hfun := by
    exact htube.subtype_mk (fun x => (Hfun x).property)
  refine
    { toFun := Hfun
      continuous_toFun := hH
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro z
    apply Subtype.ext
    change tubeMap K (radialSource (R 0) (S 0, z)) =
      tubeMap K (radialSource r0 (1, z))
    simp [R, S]
  · intro z
    apply Subtype.ext
    change tubeMap K (radialSource (R 1) (S 1, z)) =
      tubeMap K (radialSource r (s, z))
    simp [R, S]

private def movingTime (a t : unitInterval) : unitInterval :=
  ⟨(a : ℝ) * (t : ℝ), mul_nonneg a.property.1 t.property.1, by
    calc
      (a : ℝ) * (t : ℝ) ≤ (a : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left t.property.2 a.property.1
      _ ≤ 1 := by simpa only [mul_one] using a.property.2⟩

private theorem movingTime_continuous :
    Continuous (fun z : unitInterval × unitInterval => movingTime z.1 z.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun z => (movingTime z.1 z.2).property)

private theorem movingTime_zero_left (t : unitInterval) : movingTime 0 t = 0 := by
  apply Subtype.ext
  simp [movingTime]

private theorem movingTime_one_left (t : unitInterval) : movingTime 1 t = t := by
  apply Subtype.ext
  simp [movingTime]

private theorem movingTime_zero_right (a : unitInterval) : movingTime a 0 = 0 := by
  apply Subtype.ext
  simp [movingTime]

private theorem movingCircle_conjugacy
    {X : Type*} [TopologicalSpace X] (f g : C(Circle, X))
    (H : ContinuousMap.Homotopy f g) :
    let δ := H.evalAt (1 : Circle)
    (((Path.Homotopic.Quotient.mk δ).trans
        (Path.Homotopic.Quotient.mk (positiveLoop.map g.continuous))).trans
        (Path.Homotopic.Quotient.mk δ).symm) =
      Path.Homotopic.Quotient.mk (positiveLoop.map f.continuous) := by
  dsimp only
  let δ := H.evalAt (1 : Circle)
  let γf := positiveLoop.map f.continuous
  let γg := positiveLoop.map g.continuous
  let V : Path ((0 : unitInterval), (1 : Circle))
      ((1 : unitInterval), (1 : Circle)) :=
    { toFun := fun t => (t, 1)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let T : Path ((1 : unitInterval), (1 : Circle))
      ((1 : unitInterval), (1 : Circle)) :=
    positiveLoop.map
      (show Continuous (fun z : Circle => ((1 : unitInterval), z)) from
        continuous_const.prodMk continuous_id)
  let B := (V.trans T).trans V.symm
  let F0 : C(unitInterval × Circle, X) :=
    ⟨fun z => f z.2, f.continuous.comp continuous_snd⟩
  have h0 : f 1 = H (0, 1) := (H.apply_zero (1 : Circle)).symm
  have h1 : g 1 = H (1, 1) := (H.apply_one (1 : Circle)).symm
  let p0 : Path (f 1) (f 1) := B.map F0.continuous
  let p1 : Path (f 1) (f 1) := (B.map H.continuous).cast h0 h0
  have hcB : Continuous (fun z : unitInterval × unitInterval => B z.2) :=
    B.continuous.comp continuous_snd
  have hcTime : Continuous (fun z : unitInterval × unitInterval =>
      movingTime z.1 (B z.2).1) :=
    movingTime_continuous.comp (continuous_fst.prodMk hcB.fst)
  let W : Path.Homotopy p0 p1 :=
    { toFun := fun z => H (movingTime z.1 (B z.2).1, (B z.2).2)
      continuous_toFun := H.continuous.comp (hcTime.prodMk hcB.snd)
      map_zero_left := by
        intro v
        change H (movingTime 0 (B v).1, (B v).2) = f (B v).2
        rw [movingTime_zero_left, H.apply_zero]
      map_one_left := by
        intro v
        change H (movingTime 1 (B v).1, (B v).2) =
          H ((B v).1, (B v).2)
        rw [movingTime_one_left]
      prop' := by
        intro a v hv
        rcases hv with hv | hv
        · subst v
          change H (movingTime a (B 0).1, (B 0).2) = p0 0
          rw [B.source, movingTime_zero_right, H.apply_zero, p0.source]
        · rw [Set.mem_singleton_iff] at hv
          subst v
          change H (movingTime a (B 1).1, (B 1).2) = p0 1
          rw [B.target, movingTime_zero_right, H.apply_zero, p0.target] }
  have hV0 : V.map F0.continuous = Path.refl (f 1) := by
    ext t
    rfl
  have hT0 : T.map F0.continuous = γf := by
    ext t
    rfl
  have hR0 : (Path.refl (f 1)).symm = Path.refl (f 1) := by
    ext t
    rfl
  have hp0 : p0 = ((Path.refl (f 1)).trans γf).trans (Path.refl (f 1)) := by
    dsimp only [p0, B]
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    simp only [hV0, hT0, hR0]
  have hV1 : (V.map H.continuous).cast h0 h1 = δ := by
    ext t
    rfl
  have hT1 : (T.map H.continuous).cast h1 h1 = γg := by
    ext t
    change H (1, positiveLoop t) = g (positiveLoop t)
    exact H.apply_one (positiveLoop t)
  have hp1 : p1 = (δ.trans γg).trans δ.symm := by
    dsimp only [p1, B]
    rw [Path.map_trans, Path.map_trans,
      Path.cast_trans _ _ h0 h1 h0,
      Path.cast_trans _ _ h0 h1 h1,
      ← Path.map_symm, Path.cast_symm]
    simp only [hV1, hT1]
  have hp0Q : Path.Homotopic.Quotient.mk p0 =
      Path.Homotopic.Quotient.mk γf := by
    simpa only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl] using
      congrArg Path.Homotopic.Quotient.mk hp0
  have hWQ : Path.Homotopic.Quotient.mk p0 =
      Path.Homotopic.Quotient.mk p1 :=
    Path.Homotopic.Quotient.eq.mpr ⟨W⟩
  have hp1Q : Path.Homotopic.Quotient.mk p1 =
      (((Path.Homotopic.Quotient.mk δ).trans
        (Path.Homotopic.Quotient.mk γg)).trans
        (Path.Homotopic.Quotient.mk δ).symm) := by
    simpa only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] using
      congrArg Path.Homotopic.Quotient.mk hp1
  change (((Path.Homotopic.Quotient.mk δ).trans
      (Path.Homotopic.Quotient.mk γg)).trans
      (Path.Homotopic.Quotient.mk δ).symm) =
    Path.Homotopic.Quotient.mk γf
  exact hp1Q.symm.trans (hWQ.symm.trans hp0Q)

private theorem quotient_trans_inverse {X : Type*} [TopologicalSpace X]
    {a b c : X} (P : Path.Homotopic.Quotient a b)
    (Q : Path.Homotopic.Quotient b c) :
    (P.trans Q).symm = Q.symm.trans P.symm := by
  induction P using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction Q using Path.Homotopic.Quotient.ind with
    | mk q =>
      simpa only [Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm] using
          congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

/-- Coherently extend the original whisker to every inner radial torus. -/
theorem coherent_based_radial_meridian
    (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ collarBaseRadius K) (s : Circle) :
    let hrR : r < tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
    let Phi0 := radialMeridianCircleMap K (collarBaseRadius K)
      (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K) 1
    let Phirs := radialMeridianCircleMap K r hr hrR s
    ∃ delta : Path (Phi0 1) (Phirs 1),
      basedRadialMeridian K b r hr hrR s
        ((collarRadialWhisker K b p).trans
          (Path.Homotopic.Quotient.mk delta)) =
        collarBasedPositiveMeridian K b p := by
  dsimp only
  let hrR : r < tubeRadius K := hle.trans_lt (collarBaseRadius_lt_tube K)
  let f0 := radialCircle K (collarBaseRadius K) (collarBaseRadius_pos K)
    (collarBaseRadius_lt_tube K) 1
  let frs := radialCircle K r hr hrR s
  let H : ContinuousMap.Homotopy f0 frs := radialHomotopy K r hr hle s
  let delta := H.evalAt (1 : Circle)
  let eta0 := collarRadialWhisker K b p
  refine ⟨delta, ?_⟩
  have hloop := movingCircle_conjugacy f0 frs H
  have hwhisker := congrArg
    (fun loop : Path.Homotopic.Quotient (f0 1) (f0 1) =>
      (eta0.trans loop).trans eta0.symm) hloop
  rw [collarBasedPositiveMeridian_eq_basedRadialMeridian]
  simpa only [basedRadialMeridian, ← Path.Homotopic.Quotient.mk_map,
    quotient_trans_inverse, Path.Homotopic.Quotient.trans_assoc] using hwhisker

end KnotHolonomy.ProofExecution20261020.Task0505MeridionalRadialLongitude
