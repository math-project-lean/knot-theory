import KnotHolonomy.ProofExecution20261113.OriginalPoleComplementInclusion
import KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartBasedCirclePeriod

noncomputable section
open Set Filter Function MeasureTheory Manifold Topology Bundle
open scoped Topology InnerProductSpace ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open KnotHolonomy.Unknotting.KnotType (Representative S3)
open KnotHolonomy.Unknotting.SphereChart (euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family
open KnotHolonomy.ProofExecution20261113.OriginalPoleComplementInclusion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => (2 * Real.pi)
local notation "Q" => Path.Homotopic.Quotient

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartFullComplementPeriod

private theorem transported_class {X : Type} [TopologicalSpace X] {a b : X}
    (w : Path a b) (g : FundamentalGroup X b) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath w).symm g =
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk w).trans (g.toPath.trans (Path.Homotopic.Quotient.mk w).symm)) := rfl

/-- The original B4359 character, not just some nonzero character on the full
complement, extends through the same physical pole. Its actual positive circle
and inverse retain their signed values, including after an arbitrary actual
access path from any full-complement basepoint. -/
theorem actual_pole_biot_savart_period_extends_through_pole_and_access :
  ∀ (K : Representative) (p : S3) (_hK : ∀ z : Circle, K z ≠ p),
    let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
    let U : Set E := (range c)ᶜ
    let X := KnotComplement.Complement K
    ∃ j : C(U, X),
      (∀ x : U, (j x : S3) = rotatedChart p (euclideanCoordinates.symm x.1)) ∧
      ∃ α : E → E →L[ℝ] ℝ, IsOpen U ∧
        (∀ x ∈ U, ∀ v : E, α x v =
          (4*Real.pi)⁻¹ * ∫ s in Icc 0 T,
            (‖c s-x‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 => ![(c s-x) j,deriv c s j,v j] i)) ∧
        ∃ P : ∀ {a b : U}, Q a b → ℝ,
          (∀ a : U, P (Path.Homotopic.Quotient.refl a) = 0) ∧
          (∀ {a b z : U} (γ : Q a b) (η : Q b z), P (γ.trans η) = P γ + P η) ∧
          ∃ L : ∀ b : U, FundamentalGroup U b →* Multiplicative ℝ,
            (∀ (b : U) (g : FundamentalGroup U b), (L b g).toAdd = P g.toPath) ∧
            ∃ H : ∀ b : U, FundamentalGroup X (j b) →* Multiplicative ℝ,
              (∀ b : U, (H b).comp (FundamentalGroup.map j b) = L b ∧
                ∀ L' : FundamentalGroup X (j b) →* Multiplicative ℝ,
                  L'.comp (FundamentalGroup.map j b) = L b → L' = H b) ∧
              ∃ (u v : E) (R : ℝ), 0 < R ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℝ = 0 ∧
                ⟪deriv c 0,u⟫_ℝ = 0 ∧ ⟪deriv c 0,v⟫_ℝ = 0 ∧ deriv c 0 ≠ 0 ∧
                ∀ r ∈ Ioo 0 R,
                  let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
                    (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
                  let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
                  ContMDiff (𝓡 1) (𝓡 3) ∞ J ∧ Injective J ∧ (∀ z, J z ≠ p) ∧
                  Disjoint (range K) (range J) ∧ ContDiff ℝ 1 d ∧ range d ⊆ U ∧
                  ∃ (b : U) (γ : Path b b), b.1 = d 0 ∧
                    (∀ t : unitInterval, (γ t).1 = d (T * (t : ℝ))) ∧
                    (∀ t : unitInterval, ((γ.map j.continuous) t : S3) =
                      J (Circle.exp (T * (t : ℝ)))) ∧
                    let g : FundamentalGroup U b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
                    let l : FundamentalGroup X (j b) := FundamentalGroup.fromPath
                      (Path.Homotopic.Quotient.mk (γ.map j.continuous))
                    (H b l).toAdd = (L b g).toAdd ∧
                    (H b l).toAdd = (∫ t in Icc 0 T, α (d t) (deriv d t)) ∧
                    1/54 ≤ (H b l).toAdd ∧
                    (H b l⁻¹).toAdd = -(H b l).toAdd ∧ (H b l⁻¹).toAdd < 0 ∧
                    ∀ a : X, Nonempty (Path a (j b)) ∧ ∀ w : Path a (j b),
                      let q := Path.Homotopic.Quotient.mk w
                      let k : FundamentalGroup X a := FundamentalGroup.fromPath
                        (q.trans (l.toPath.trans q.symm))
                      let A : FundamentalGroup X a →* Multiplicative ℝ :=
                        (H b).comp (FundamentalGroup.fundamentalGroupMulEquivOfPath w).toMonoidHom
                      (A k).toAdd = (H b l).toAdd ∧
                      (A k⁻¹).toAdd = (H b l⁻¹).toAdd := by
  intro K p hK
  let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
  let U : Set E := (range c)ᶜ
  let X := KnotComplement.Complement K
  obtain ⟨j, hj, hbij⟩ := actual_pole_complement_map_pi1_bijective K p hK
  obtain ⟨α, ho, hlit, P, hP0, hPadd, L, hL, u, v, R, hR, hu, hv, huv, htu, htv, hreg, hsmall⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartBasedCirclePeriod.actual_pole_biot_savart_based_circle_has_its_positive_period K p hK
  let e (b : U) : FundamentalGroup U b ≃* FundamentalGroup X (j b) :=
    MulEquiv.ofBijective (FundamentalGroup.map j b) (hbij b)
  let H (b : U) : FundamentalGroup X (j b) →* Multiplicative ℝ :=
    (L b).comp (e b).symm.toMonoidHom
  have hrestrict (b : U) : (H b).comp (FundamentalGroup.map j b) = L b := by
    ext g
    change L b ((e b).symm (e b g)) = L b g
    rw [MulEquiv.symm_apply_apply]
  have hunique (b : U) (L' : FundamentalGroup X (j b) →* Multiplicative ℝ)
      (h : L'.comp (FundamentalGroup.map j b) = L b) : L' = H b := by
    ext k
    obtain ⟨g, rfl⟩ := (hbij b).2 k
    exact (DFunLike.congr_fun h g).trans (DFunLike.congr_fun (hrestrict b) g).symm
  refine ⟨j, hj, α, ho, hlit, P, hP0, hPadd, L, hL, H, fun b => ⟨hrestrict b, hunique b⟩,
    u, v, R, hR, hu, hv, huv, htu, htv, hreg, ?_⟩
  intro r hr
  let J : Circle → S3 := fun z => rotatedChart p (euclideanCoordinates.symm
    (c 0 + r • ((z : ℂ).re • u + (z : ℂ).im • v)))
  let d : ℝ → E := fun t => euclideanCoordinates (rotatedChartInverse p (J (Circle.exp t)))
  obtain ⟨hJ, hJinj, hJp, hdis, hd, hsub, b, γ, hb, hγ, hread, hpos, hsign, hneg⟩ := hsmall r hr
  have himage (t : unitInterval) : ((γ.map j.continuous) t : S3) = J (Circle.exp (T * (t : ℝ))) := by
    change (j (γ t) : S3) = _
    rw [hj, hγ]
    change rotatedChart p (euclideanCoordinates.symm (euclideanCoordinates
      (rotatedChartInverse p (J (Circle.exp (T * (t : ℝ))))))) = _
    rw [euclideanCoordinates.symm_apply_apply, rotatedChart_right_inv p _ (hJp _)]
  let g : FundamentalGroup U b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let l : FundamentalGroup X (j b) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map j.continuous))
  have hmap : FundamentalGroup.map j b g = l := rfl
  have hvalue : (H b l).toAdd = (L b g).toAdd := by
    rw [← hmap]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (hrestrict b) g)
  have hvalueInv : (H b l⁻¹).toAdd = (L b g⁻¹).toAdd := by
    have hm : FundamentalGroup.map j b g⁻¹ = l⁻¹ := by rw [map_inv, hmap]
    rw [← hm]
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (hrestrict b) g⁻¹)
  refine ⟨hJ, hJinj, hJp, hdis, hd, hsub, b, γ, hb, hγ, himage, hvalue, hvalue.trans hread,
    hvalue.symm ▸ hpos, hvalueInv.trans (hsign.trans (congrArg Neg.neg hvalue.symm)),
    hvalueInv.symm ▸ hneg, ?_⟩
  intro a
  refine ⟨⟨KnotComplementPathConnected.path K a (j b)⟩, ?_⟩
  intro w
  let W := FundamentalGroup.fundamentalGroupMulEquivOfPath w
  let k : FundamentalGroup X a := FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk w).trans (l.toPath.trans (Path.Homotopic.Quotient.mk w).symm))
  have hback : W.symm l = k := transported_class w l
  have hforward : W k = l := hback ▸ W.apply_symm_apply l
  constructor
  · change (H b (W k)).toAdd = (H b l).toAdd
    rw [hforward]
  · change (H b (W k⁻¹)).toAdd = (H b l⁻¹).toAdd
    rw [map_inv, hforward]

end KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartFullComplementPeriod
