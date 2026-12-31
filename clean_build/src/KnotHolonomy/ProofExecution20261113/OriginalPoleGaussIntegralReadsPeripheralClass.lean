import KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartLocallyExactNotGlobally
import KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartBasedCirclePeriod
import KnotHolonomy.ProofExecution20261113.OriginalPoleComplementInclusion
import KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartPeripheralFactor

noncomputable section
open Set Filter Function MeasureTheory Manifold Topology Bundle CategoryTheory
open scoped Topology InnerProductSpace ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Unknotting.SphereChart (euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family
open DoubleTwistCutMeridians (positiveRepresentative)
open KnotExteriorPeripheralLoops (ComplementGroup complementMeridian)
open DoubleTwistCanonicalPeripheral
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass positiveLoop_apply)

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => (2 * Real.pi)
local notation "Q" => Path.Homotopic.Quotient
local notation "τ" => FundamentalGroup.fundamentalGroupMulEquivOfPath

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass

-- Numeric 0 in the kernel private name is a Name.num, not the string "0".
-- These references are to declaration-audited constants in the four first objects.
private def firstPrivate (tail : String) (n : Lean.Name) : Lean.Name :=
  let modName := ((Lean.Name.mkSimple "KnotHolonomy").str "ProofExecution20261113").str tail
  ((Lean.Name.mkSimple "_private").append modName |>.num 0).append (modName.append n)

local macro "parentForm(" n:ident ")" : term =>
  pure (Lean.mkIdent (firstPrivate "OriginalPoleBiotSavartLocallyExactNotGlobally" n.getId))
local macro "parentClock(" n:ident ")" : term =>
  pure (Lean.mkIdent (firstPrivate "OriginalPoleBiotSavartBasedCirclePeriod" n.getId))
local macro "parentPole(" n:ident ")" : term =>
  pure (Lean.mkIdent (firstPrivate "OriginalPoleComplementInclusion" n.getId))
local macro "parentFactor(" n:ident ")" : term =>
  pure (Lean.mkIdent (firstPrivate "OriginalPoleBiotSavartPeripheralFactor" n.getId))

private abbrev readAtPole (p : S3) (J : Circle → S3) (s : ℝ) : E :=
  euclideanCoordinates (rotatedChartInverse p (J (Circle.exp s)))
private abbrev spatial (K : Representative) (p : S3) : Set E :=
  (range (readAtPole p K))ᶜ

/-- Both clocks are the native Circle.exp clock. Rows are the displacement
c-d, then the K derivative, then the test derivative, in that order. -/
def orderedPoleGaussIntegral (K : Representative) (p : S3) (J : Circle → S3) : ℝ :=
  let c : ℝ → E := readAtPole p K
  let d : ℝ → E := readAtPole p J
  (4 * Real.pi)⁻¹ * ∫ q : ℝ × ℝ in Icc 0 T ×ˢ Icc 0 T,
    (‖d q.2 - c q.1‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 =>
      ![(c q.1 - d q.2) j, deriv c q.1 j, deriv d q.2 j] i)

private def readCurve (K : Representative) (p : S3) (hp : ∀ z : Circle, K z ≠ p)
    (J : Circle → S3) (hJ : ContMDiff (𝓡 1) (𝓡 3) ∞ J) (hJp : ∀ z, J z ≠ p)
    (hdis : ∀ z, J z ∉ range K) : C(Circle, spatial K p) := by
  let f : Circle → E := fun z => euclideanCoordinates (rotatedChartInverse p (J z))
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    euclideanCoordinates.continuous.continuousAt.comp
      ((rotatedChartInverse_contMDiffAt p (J z) (hJp z)).continuousAt.comp hJ.continuous.continuousAt)
  have hU (z : Circle) : f z ∈ spatial K p := by
    rintro ⟨s, hs⟩
    have hi := congrArg (rotatedChart p) (euclideanCoordinates.injective hs)
    change rotatedChart p (rotatedChartInverse p (K (Circle.exp s))) =
      rotatedChart p (rotatedChartInverse p (J z)) at hi
    rw [rotatedChart_right_inv p _ (hp _), rotatedChart_right_inv p _ (hJp _)] at hi
    exact hdis z ⟨_, hi⟩
  exact ⟨fun z => ⟨f z,hU z⟩, hf.subtype_mk hU⟩

private theorem readCurve_image (K : Representative) (p : S3) (hp : ∀ z : Circle, K z ≠ p)
    (j : C(spatial K p, KnotComplement.Complement K))
    (hj : ∀ x : spatial K p, (j x : S3) = rotatedChart p (euclideanCoordinates.symm x.1))
    (J : C(Circle, KnotComplement.Complement K))
    (hJ : ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3))) (hJp : ∀ z, (J z : S3) ≠ p) :
    j.comp (readCurve K p hp (fun z => (J z : S3)) hJ hJp (fun z => (J z).2)) = J := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (j (readCurve K p hp _ hJ hJp (fun w => (J w).2) z) : S3) = (J z : S3)
  rw [hj]
  change rotatedChart p (euclideanCoordinates.symm (euclideanCoordinates
    (rotatedChartInverse p (J z)))) = (J z : S3)
  rw [euclideanCoordinates.symm_apply_apply, rotatedChart_right_inv p _ (hJp z)]

private theorem readNativeClock {U : Set E} (ho : IsOpen U) (α : E → E →L[ℝ] ℝ)
    (hloc : ∀ a ρ, Metric.ball a ρ ⊆ U →
      ∃ f : E → ℝ, ∀ x ∈ Metric.ball a ρ, HasFDerivAt f (α x) x)
    (hα : ∀ x ∈ U, ContinuousAt α x)
    (F : C(Circle,U)) (d : ℝ → E) (hd : ContDiff ℝ 1 d)
    (hclock : ∀ t : ℝ, (F (Circle.exp t)).1 = d t) :
    ((parentClock(basedCharacter) ho α hloc (F 1)) (FundamentalGroup.map F 1 positiveClass)).toAdd =
      ∫ t in Icc 0 T, α (d t) (deriv d t) := by
  let γ : Path (F 1) (F 1) := positiveLoop.map F.continuous
  let f : ℝ → E := fun t => d (T * t)
  have hf : ContDiff ℝ 1 f := hd.comp (contDiff_const.mul contDiff_id)
  have hfU (t : ℝ) : f t ∈ U := by
    change d (T*t) ∈ U
    rw [← hclock (T*t)]
    exact (F (Circle.exp (T*t))).2
  have hγ (t : unitInterval) : (γ t).1 = f t := by
    change (F (positiveLoop t)).1 = f t
    rw [positiveLoop_apply]
    exact hclock _
  change parentClock(increment) ho α hloc (Path.Homotopic.Quotient.mk γ) = _
  exact (parentClock(increment_reads) ho α hloc γ hα f hf hfU hγ).trans
    (parentClock(unit_clock_integral) α d hd)

private theorem chart_conj_reads {U : Set E} (ho : IsOpen U) (α : E → E →L[ℝ] ℝ)
    (hloc : ∀ a ρ, Metric.ball a ρ ⊆ U →
      ∃ f : E → ℝ, ∀ x ∈ Metric.ball a ρ, HasFDerivAt f (α x) x)
    {b₀ b : U} (w : Path b₀ b) (g : FundamentalGroup U b) :
    parentClock(basedCharacter) ho α hloc b₀ ((τ w).symm g) =
      parentClock(basedCharacter) ho α hloc b g := by
  apply Multiplicative.toAdd.injective
  let q := Path.Homotopic.Quotient.mk w
  change parentClock(increment) ho α hloc (q.trans (g.toPath.trans q.symm)) =
    parentClock(increment) ho α hloc g.toPath
  rw [parentClock(increment_trans), parentClock(increment_trans), parentClock(increment_symm)]
  ring

private theorem access_independent {X : Type} [TopologicalSpace X] {a b : X}
    (A : FundamentalGroup X a →* Multiplicative ℝ) (u v : Path a b)
    (g : FundamentalGroup X b) :
    A ((τ u).symm g) = A ((τ v).symm g) := by
  let q := Path.Homotopic.Quotient.mk u
  let r := Path.Homotopic.Quotient.mk v
  let l : FundamentalGroup X a := FundamentalGroup.fromPath (q.trans r.symm)
  have hs : (q.trans r.symm).symm = r.trans q.symm := by
    let q' : (FundamentalGroupoid.mk a : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk b := q
    let r' : (FundamentalGroupoid.mk a : FundamentalGroupoid X) ⟶ FundamentalGroupoid.mk b := r
    change CategoryTheory.Groupoid.inv (q' ≫ CategoryTheory.Groupoid.inv r') =
      r' ≫ CategoryTheory.Groupoid.inv q'
    simp [CategoryTheory.Groupoid.inv_eq_inv]
  have he : (τ u).symm g = l⁻¹ * ((τ v).symm g) * l := by
    change q.trans (g.toPath.trans q.symm) =
      (q.trans r.symm).trans ((r.trans (g.toPath.trans r.symm)).trans (q.trans r.symm).symm)
    rw [hs]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc r.symm r, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc r.symm r, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [he, map_mul, map_mul, map_inv]
  calc
    _ = (A l)⁻¹ * (A l) * A ((τ v).symm g) := by ac_rfl
    _ = _ := by simp

private theorem allClockIntegrals {m : ℕ} {p : S3}
    (hp : ∀ z : Circle, positiveRepresentative m z ≠ p)
    (j : C(spatial (positiveRepresentative m) p, KnotComplement.Complement (positiveRepresentative m)))
    (hj : ∀ x, (j x : S3) = rotatedChart p (euclideanCoordinates.symm x.1))
    (α : E → E →L[ℝ] ℝ) (ho : IsOpen (spatial (positiveRepresentative m) p))
    (hloc : ∀ a ρ, Metric.ball a ρ ⊆ spatial (positiveRepresentative m) p →
      ∃ f : E → ℝ, ∀ x ∈ Metric.ball a ρ, HasFDerivAt f (α x) x)
    (hα : ∀ x ∈ spatial (positiveRepresentative m) p, ContinuousAt α x)
    {b₀ : spatial (positiveRepresentative m) p}
    (e₀ : FundamentalGroup (spatial (positiveRepresentative m) p) b₀ ≃*
      FundamentalGroup (KnotComplement.Complement (positiveRepresentative m)) (j b₀))
    (he₀ : ∀ g, e₀ g = FundamentalGroup.map j b₀ g)
    (w₀ : Path (KnotExterior.exteriorInclusion (positiveRepresentative m)
      (KnotExterior.boundaryPoint (positiveRepresentative m))) (j b₀))
    (J : C(Circle, KnotComplement.Complement (positiveRepresentative m)))
    (hJ : ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3))) (hJp : ∀ z, (J z : S3) ≠ p)
    (w : Path (KnotExterior.exteriorInclusion (positiveRepresentative m)
      (KnotExterior.boundaryPoint (positiveRepresentative m))) (J 1)) :
    let A := (parentClock(basedCharacter) ho α hloc b₀).comp
      (e₀.symm.toMonoidHom.comp (τ w₀).toMonoidHom)
    let d := readAtPole p (fun z => (J z : S3))
    (A ((τ w).symm (FundamentalGroup.map J 1 positiveClass))).toAdd =
      ∫ t in Icc 0 T, α (d t) (deriv d t) := by
  let K := positiveRepresentative m
  let U := spatial K p
  let d := readAtPole p (fun z => (J z : S3))
  let F := readCurve K p hp (fun z => (J z : S3)) hJ hJp (fun z => (J z).2)
  let L := parentClock(basedCharacter) ho α hloc
  let A := (L b₀).comp (e₀.symm.toMonoidHom.comp (τ w₀).toMonoidHom)
  have hJF : j.comp F = J := readCurve_image K p hp j hj J hJ hJp
  have hd : ContDiff ℝ 1 d := (parentForm(pole_smooth) p _ hJ hJp).of_le (by simp)
  have hread := readNativeClock ho α hloc hα F d hd (fun _ => rfl)
  suffices hall : ∀ v : Path _ ((j.comp F) 1),
      (A ((τ v).symm (FundamentalGroup.map (j.comp F) 1 positiveClass))).toAdd =
        ∫ t in Icc 0 T, α (d t) (deriv d t) by
    rw [hJF] at hall
    exact hall w
  intro v
  let g : FundamentalGroup U (F 1) := FundamentalGroup.map F 1 positiveClass
  let h : FundamentalGroup (KnotComplement.Complement K) (j (F 1)) :=
    FundamentalGroup.map j (F 1) g
  have hm : FundamentalGroup.map (j.comp F) 1 positiveClass = h := by
    change Path.Homotopic.Quotient.map positiveClass.toPath (j.comp F) = Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map positiveClass.toPath F) j
    rw [← Path.Homotopic.Quotient.map_comp]
  obtain ⟨s⟩ := parentPole(spatial_joined) K p hp b₀ (F 1)
  let t := s.map j.continuous
  let g₀ := (τ s).symm g
  have htg : τ t (e₀ g₀) = h := by
    rw [he₀, ← DoubleTwistComplementInfinity.basedPathTransport_map, MulEquiv.apply_symm_apply]
  let v₀ := w₀.trans t
  have hv₀ : (τ v₀).symm h = (τ w₀).symm (e₀ g₀) := by
    apply (τ v₀).injective
    rw [MulEquiv.apply_symm_apply, DoubleTwistCutMeridianComparison.basedTransport_trans,
      MulEquiv.apply_symm_apply, htg]
  have hleft : A ((τ v).symm (FundamentalGroup.map (j.comp F) 1 positiveClass)) =
      A ((τ w₀).symm (e₀ g₀)) :=
    (congrArg (fun k => A ((τ v).symm k)) hm).trans
      ((access_independent A v v₀ h).trans (congrArg A hv₀))
  calc
    _ = (A ((τ w₀).symm (e₀ g₀))).toAdd := congrArg Multiplicative.toAdd hleft
    _ = (L b₀ g₀).toAdd := by
      change (L b₀ (e₀.symm (τ w₀ ((τ w₀).symm (e₀ g₀))))).toAdd = _
      rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
    _ = _ := (congrArg Multiplicative.toAdd (chart_conj_reads ho α hloc s g)).trans hread

/-- One period character on the genuine peripheral basepoint, calibrated
once by the positive small analytic circle, reads every smooth closed test
curve at the very same rotated pole. Access paths do not change the read. -/
theorem actual_positive_double_twist_gauss_integral_reads_its_integer_class :
  ∀ (m : ℕ) (p : S3) (_hp : ∀ z : Circle, positiveRepresentative m z ≠ p),
    let K := positiveRepresentative m
    let X := KnotComplement.Complement K
    let a : X := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ A : ComplementGroup K →* Multiplicative ℝ,
      let k := (A (complementMeridian K)).toAdd
      k ≠ 0 ∧
      (∀ g : ComplementGroup K, (A g).toAdd = k * ((actualIntegerMap m g).toAdd : ℝ)) ∧
      ∀ (J : C(Circle, X)) (_hJ : ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (J z : S3)))
        (_hJp : ∀ z, (J z : S3) ≠ p) (w : Path a (J 1)),
        let g := (τ w).symm (FundamentalGroup.map J 1 positiveClass)
        let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
        let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
        (4 * Real.pi)⁻¹ * (∫ q : ℝ × ℝ in Icc 0 T ×ˢ Icc 0 T,
          (‖d q.2 - c q.1‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 =>
            ![(c q.1 - d q.2) j, deriv c q.1 j, deriv d q.2 j] i)) = (A g).toAdd := by
  intro m p hp
  let K := positiveRepresentative m
  let X := KnotComplement.Complement K
  let a : X := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
  let c := readAtPole p K
  let U := spatial K p
  obtain ⟨j,hj,hbij⟩ := OriginalPoleComplementInclusion.actual_pole_complement_map_pi1_bijective K p hp
  obtain ⟨α,ho,hlit,hdiff,hloc,_,u,v,R,hR,_,_,_,_,_,_,hs⟩ :=
    OriginalPoleBiotSavartLocallyExactNotGlobally.actual_pole_biot_savart_form_locally_exact_not_globally K p hp
  let r := R/2
  let J₀ : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
    (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
  let d₀ := readAtPole p J₀
  obtain ⟨hJ₀,_,hJ₀p,hdis,hd₀,_,_,hpos⟩ := hs r ⟨half_pos hR,half_lt_self hR⟩
  have hmiss (z : Circle) : J₀ z ∉ range K :=
    fun hz => Set.disjoint_left.mp hdis hz ⟨z,rfl⟩
  let F₀ := readCurve K p hp J₀ hJ₀ hJ₀p hmiss
  let b₀ : U := F₀ 1
  let e₀ := MulEquiv.ofBijective (FundamentalGroup.map j b₀) (hbij b₀)
  let w₀ := KnotComplementPathConnected.path K a (j b₀)
  let L := parentClock(basedCharacter) ho α hloc
  let A := (L b₀).comp (e₀.symm.toMonoidHom.comp (τ w₀).toMonoidHom)
  have hα (x : E) (hx : x ∈ U) : ContinuousAt α x := (hdiff x hx).1.continuousAt
  let g₀ := FundamentalGroup.map F₀ 1 positiveClass
  let k₀ : ComplementGroup K := (τ w₀).symm (e₀ g₀)
  have hval : (A k₀).toAdd = ∫ t in Icc 0 T, α (d₀ t) (deriv d₀ t) := by
    change (L b₀ (e₀.symm (τ w₀ ((τ w₀).symm (e₀ g₀))))).toAdd = _
    rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
    exact readNativeClock ho α hloc hα F₀ d₀ hd₀ (fun _ => rfl)
  have hfactor := parentFactor(peripheral_real_factor) m A
  have hnz : (A (complementMeridian K)).toAdd ≠ 0 := by
    intro hz
    have he := hfactor k₀
    rw [hz,zero_mul] at he
    change (1:ℝ)/54 ≤ ∫ t in Icc 0 T, α (d₀ t) (deriv d₀ t) at hpos
    rw [← hval,he] at hpos
    norm_num at hpos
  refine ⟨A,hnz,hfactor,?_⟩
  intro J hJ hJp w
  let d := readAtPole p (fun z => (J z : S3))
  have hc : ContDiff ℝ 1 c := (parentForm(pole_smooth) p K K.contMDiff hp).of_le (by simp)
  have hd : ContDiff ℝ 1 d := (parentForm(pole_smooth) p _ hJ hJp).of_le (by simp)
  let F := readCurve K p hp (fun z => (J z : S3)) hJ hJp (fun z => (J z).2)
  have hdU : range d ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact (F (Circle.exp t)).2
  have hdα (t : ℝ) : α (d t) (deriv d t) = parentForm(form) c (d t) (deriv d t) :=
    (hlit _ (hdU ⟨t,rfl⟩) _).trans (parentForm(literal_form) c hc (hdU ⟨t,rfl⟩) _).symm
  have hGauss : (∫ t in Icc 0 T, α (d t) (deriv d t)) =
      orderedPoleGaussIntegral K p (fun z => (J z : S3)) := by
    simp_rw [hdα]
    exact parentForm(period_is_rectangle) c d hc hd hdU
  exact hGauss.symm.trans (allClockIntegrals hp j hj α ho hloc hα e₀ (fun _ => rfl) w₀ J hJ hJp w).symm

end KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
