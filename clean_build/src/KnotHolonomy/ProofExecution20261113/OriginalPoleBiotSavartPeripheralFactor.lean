import KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartFullComplementPeriod
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

noncomputable section
open Set Filter Function MeasureTheory Manifold Topology Bundle
open scoped Topology InnerProductSpace ContDiff Manifold unitInterval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.Unknotting.SphereChart (euclideanCoordinates)
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family
open DoubleTwistCutMeridians (positiveRepresentative)
open KnotExteriorPeripheralLoops (ComplementGroup complementMeridian complementFramedLongitude)
open DoubleTwistCanonicalPeripheral
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveClass)

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => (2 * Real.pi)
local notation "Q" => Path.Homotopic.Quotient

namespace KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartPeripheralFactor

private theorem peripheral_real_factor (m : ℕ)
    (A : ComplementGroup (positiveRepresentative m) →* Multiplicative ℝ)
    (g : ComplementGroup (positiveRepresentative m)) :
    (A g).toAdd =
      (A (complementMeridian (positiveRepresentative m))).toAdd * ((actualIntegerMap m g).toAdd : ℝ) := by
  have hp : Abelianization.of g = Abelianization.of (complementMeridian (positiveRepresentative m)) ^
      (actualIntegerMap m g).toAdd := by
    apply (actualAbelianization m).injective
    rw [map_zpow, actualAbelianization_meridian, ← actualIntegerMap_apply]
    change Multiplicative.ofAdd (actualIntegerMap m g).toAdd =
      Multiplicative.ofAdd ((actualIntegerMap m g).toAdd • (1 : ℤ))
    simp
  have he := congrArg (Abelianization.lift A) hp
  rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of] at he
  have ht := congrArg Multiplicative.toAdd he
  change (A g).toAdd = (actualIntegerMap m g).toAdd •
    (A (complementMeridian (positiveRepresentative m))).toAdd at ht
  simpa only [zsmul_eq_mul, mul_comm] using ht

/-- The original pole period factors at the actual peripheral basepoint after
transport of the same positive determinant-integral circle. -/
theorem actual_positive_double_twist_biot_savart_character_factors :
  ∀ (m : ℕ) (p : S3) (_hp : ∀ z : Circle, positiveRepresentative m z ≠ p),
    let K := positiveRepresentative m
    let c : ℝ → E := fun s => euclideanCoordinates (rotatedChartInverse p (K (Circle.exp s)))
    let U : Set E := (range c)ᶜ
    let X := KnotComplement.Complement K
    let a : X := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ j : C(U, X),
      (∀ x : U, (j x : S3) = rotatedChart p (euclideanCoordinates.symm x.1)) ∧
      ∃ α : E → E →L[ℝ] ℝ, IsOpen U ∧
        (∀ x ∈ U, ∀ v : E, α x v =
          (4 * Real.pi)⁻¹ * ∫ s in Icc 0 T,
            (‖c s - x‖⁻¹)^3 * Matrix.det (fun i j : Fin 3 => ![(c s - x) j, deriv c s j, v j] i)) ∧
        ∃ P : ∀ {a b : U}, Q a b → ℝ,
          (∀ x : U, P (Path.Homotopic.Quotient.refl x) = 0) ∧
          (∀ {x y z : U} (γ : Q x y) (η : Q y z), P (γ.trans η) = P γ + P η) ∧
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
                    Nonempty (Path a (j b)) ∧ ∀ w : Path a (j b),
                      let q := Path.Homotopic.Quotient.mk w
                      let k : ComplementGroup K := FundamentalGroup.fromPath
                        (q.trans (l.toPath.trans q.symm))
                      let A : ComplementGroup K →* Multiplicative ℝ :=
                        (H b).comp (FundamentalGroup.fundamentalGroupMulEquivOfPath w).toMonoidHom
                      let scale : ℝ := (A (complementMeridian K)).toAdd
                      (A k).toAdd = (H b l).toAdd ∧
                      (A k⁻¹).toAdd = (H b l⁻¹).toAdd ∧
                      (A k).toAdd = (∫ t in Icc 0 T, α (d t) (deriv d t)) ∧
                      1/54 ≤ (A k).toAdd ∧
                      scale ≠ 0 ∧
                      (∀ x : ComplementGroup K, (A x).toAdd =
                        scale * ((actualIntegerMap m x).toAdd : ℝ)) := by
  intro m p hp
  let K := positiveRepresentative m
  let X := KnotComplement.Complement K
  let a : X := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
  obtain ⟨j, hj, α, ho, hlit, P, hP0, hPadd, L, hL, H, hH,
      u, v, R, hR, hu, hv, huv, htu, htv, hreg, hsmall⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartFullComplementPeriod.actual_pole_biot_savart_period_extends_through_pole_and_access K p hp
  refine ⟨j, hj, α, ho, hlit, P, hP0, hPadd, L, hL, H, hH,
    u, v, R, hR, hu, hv, huv, htu, htv, hreg, ?_⟩
  intro r hr
  obtain ⟨hJ, hJinj, hJp, hdis, hd, hsub, b, γ, hb, hγ, himage,
      hvalue, hread, hpos, hsign, hneg, haccess⟩ := hsmall r hr
  obtain ⟨hw, hwread⟩ := haccess a
  refine ⟨hJ, hJinj, hJp, hdis, hd, hsub, b, γ, hb, hγ, himage,
    hvalue, hread, hpos, hsign, hneg, hw, ?_⟩
  intro w
  obtain ⟨hforward, hback⟩ := hwread w
  let l : FundamentalGroup X (j b) := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (γ.map j.continuous))
  let q := Path.Homotopic.Quotient.mk w
  let k : ComplementGroup K := FundamentalGroup.fromPath (q.trans (l.toPath.trans q.symm))
  let A : ComplementGroup K →* Multiplicative ℝ :=
    (H b).comp (FundamentalGroup.fundamentalGroupMulEquivOfPath w).toMonoidHom
  have hk : 1/54 ≤ (A k).toAdd := hforward.symm ▸ hpos
  have hfactor := peripheral_real_factor m A
  have hnz : (A (complementMeridian K)).toAdd ≠ 0 := by
    intro hz
    have hzero := hfactor k
    rw [hz, zero_mul] at hzero
    rw [hzero] at hk
    norm_num at hk
  exact ⟨hforward, hback, hforward.trans hread, hk, hnz, hfactor⟩

end KnotHolonomy.ProofExecution20261113.OriginalPoleBiotSavartPeripheralFactor
