import KnotHolonomy.ContractRevision20261030.ActualNormalCoulombFiniteOrderGain
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCoulombFiniteOrderGain

/-!
SOURCE_ONLY until matching complete kernel-on receipts exist.

The required finite-order bootstrap allows a smooth zeroth-order matrix
coupling the original coefficient outputs. Only the true forcing is
assumed to have the indicated high local order; the value starts in L2.
The high order of the complete corrected divergence source is derived
jointly for all coefficient outputs at each induction step.

The actual original weight-log and connection coefficients still have to
be identified with this matrix, and the original high target has to
supply the forcing order. No such remaining supplier, global jet bound
or high-core admission is added to the final contract.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.FullContracts20261013.ASDDomains (coefficientDimension)
open KnotHolonomy.ContractRevision20261029
open ActualNormalCoulombCoefficients ActualOrdinaryCoulombCoefficients ActualOffAxisCoulombLocalGain
open KnotHolonomy.ContractRevision20261030
open ActualLocalWeakPartialRegularity ActualNormalCoulombFiniteOrderGain
open ActualOrdinaryCoulombFiniteOrderGain

/-- The actual finite row shape; a future physical caller identifies all
entries, including the signed weight-log and connection terms. -/
def coupledLowerSource
    (L : Fin 4 → Fin coefficientDimension → Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
    (F f : Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
    (r : Fin 4) (out : Fin coefficientDimension) (z : Model 4) : ℝ :=
  F r out z + ∑ i : Fin 4 × Fin coefficientDimension, L r out i.1 i.2 z*f i.1 i.2 z

theorem coupledLowerSource_localSobolev
    (U : Set (Model 4)) (hU : IsOpen U) (k : ℝ)
    (L : Fin 4 → Fin coefficientDimension → Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
    (F f : Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
    (hL : ∀ r out j a, ContDiffOn ℝ ∞ (L r out j a) U)
    (hF : ∀ r out, nativeLocalFourierSobolev U (F r out) k)
    (hf : ∀ j out, nativeLocalFourierSobolev U (f j out) k)
    (r : Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev U (coupledLowerSource L F f r out) k := by
  unfold coupledLowerSource
  apply nativeLocalFourierSobolev_add (hF r out)
  apply nativeLocalFourierSobolev_finsetSum
  intro i
  exact nativeLocalFourierSobolev_mul_contDiffOn hU (hf i.1 i.2) (hL r out i.1 i.2)

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Same normal principal system, all original coefficient outputs at
once. Only the value L2 and true forcing Hk are required locally. -/
theorem actualNormalCoulomb_local_coupled_lower_gain
    (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (k : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (L : Fin 4 → Fin coefficientDimension → Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
        (F f : Fin 4 → Fin coefficientDimension → Model 4 → ℝ),
        (∀ r out j a, ContDiffOn ℝ ∞ (L r out j a) U) →
        (∀ r out, nativeLocalFourierSobolev U (F r out) (k : ℝ)) →
        (∀ j out, LocallyL2 U (f j out)) →
        (∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U ∩ {z | ASDGeometry.normalProjection z ≠ 0} →
            (∫ z, coupledLowerSource L F f r out z*test z) =
              -(∑ p : Fin 4 × Fin 4, ∫ z,
                actualCoulombLocalFlux (actualNormalCoulombCoefficient S s z0)
                  (fun j => f j out) r p z*fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j out, nativeLocalFourierSobolev Q (f j out) ((k : ℝ)+1) := by
  induction k generalizing U with
  | zero =>
      obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
        actualNormalCoulomb_local_gain_one S hS s z0 U hU hUc hz0
      refine ⟨Q,hQ,hzQ,hQU,?_⟩
      intro L F f hL hF hf hflux j out
      have hf0 (j out) := nativeLocalFourierSobolev_order_zero U (f j out) (hf j out)
      have hF0 (r out) : nativeLocalFourierSobolev U (F r out) 0 := by
        simpa only [Nat.cast_zero] using hF r out
      have hsource (r) := coupledLowerSource_localSobolev U hU 0 L F f hL hF0 hf0 r out
      simpa only [Nat.cast_zero,zero_add] using
        hgain (fun j => f j out) (fun r => coupledLowerSource L F f r out)
          (fun j => hf j out) (fun r => (hsource r).1) (fun r => hflux r out) j
  | succ k ih =>
      obtain ⟨V,hV,hzV,hVU,hprevious⟩ := ih U hU hUc hz0
      have hVc : V ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
        hVU.trans hUc
      obtain ⟨Q,hQ,hzQ,hQV,hgain⟩ :=
        actualNormalCoulomb_local_finite_order_gain S hS s z0 (k+1) V hV hVc hzV
      refine ⟨Q,hQ,hzQ,hQV.trans hVU,?_⟩
      intro L F f hL hF hf hflux
      have hFk (r out) : nativeLocalFourierSobolev U (F r out) (k : ℝ) :=
        actualLocalSobolev_order_mono (by exact_mod_cast Nat.le_succ k) (hF r out)
      have hfV (j out) : nativeLocalFourierSobolev V (f j out) ((k+1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using
          hprevious L F f hL hFk hf hflux j out
      have hsource (r out) :
          nativeLocalFourierSobolev V (coupledLowerSource L F f r out) ((k+1 : ℕ) : ℝ) :=
        coupledLowerSource_localSobolev V hV _ L F f
          (fun r out j a => (hL r out j a).mono hVU)
          (fun r out => actualLocalSobolev_restrict hVU (hF r out)) hfV r out
      intro j out
      apply hgain (fun j => f j out) (fun r => coupledLowerSource L F f r out)
        (fun j => hfV j out) (fun r => hsource r out) ?_ j
      intro r test ht hc hsub
      exact hflux r out test ht hc (fun z hz => ⟨hVU (hsub hz).1,(hsub hz).2⟩)

/-- Same ordinary principal system, all original coefficient outputs at
once. Only the value L2 and true forcing Hk are required locally. -/
theorem actualOrdinaryCoulomb_local_coupled_lower_gain
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) (z0 : Model 4) (k : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ (extChartAt (𝓡 4) q).target)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (L : Fin 4 → Fin coefficientDimension → Fin 4 → Fin coefficientDimension → Model 4 → ℝ)
        (F f : Fin 4 → Fin coefficientDimension → Model 4 → ℝ),
        (∀ r out j a, ContDiffOn ℝ ∞ (L r out j a) U) →
        (∀ r out, nativeLocalFourierSobolev U (F r out) (k : ℝ)) →
        (∀ j out, LocallyL2 U (f j out)) →
        (∀ r out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
          tsupport test ⊆ U →
            (∫ z, coupledLowerSource L F f r out z*test z) =
              -(∑ p : Fin 4 × Fin 4, ∫ z,
                actualCoulombLocalFlux (actualOrdinaryCoulombCoefficient G g q z0)
                  (fun j => f j out) r p z*fderiv ℝ test z (actualCoulombFluxDirections p))) →
        ∀ j out, nativeLocalFourierSobolev Q (f j out) ((k : ℝ)+1) := by
  induction k generalizing U with
  | zero =>
      obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
        actualOrdinaryCoulomb_local_gain_one G g q z0 U hU hUc hz0
      refine ⟨Q,hQ,hzQ,hQU,?_⟩
      intro L F f hL hF hf hflux j out
      have hf0 (j out) := nativeLocalFourierSobolev_order_zero U (f j out) (hf j out)
      have hF0 (r out) : nativeLocalFourierSobolev U (F r out) 0 := by
        simpa only [Nat.cast_zero] using hF r out
      have hsource (r) := coupledLowerSource_localSobolev U hU 0 L F f hL hF0 hf0 r out
      simpa only [Nat.cast_zero,zero_add] using
        hgain (fun j => f j out) (fun r => coupledLowerSource L F f r out)
          (fun j => hf j out) (fun r => (hsource r).1) (fun r => hflux r out) j
  | succ k ih =>
      obtain ⟨V,hV,hzV,hVU,hprevious⟩ := ih U hU hUc hz0
      have hVc : V ⊆ (extChartAt (𝓡 4) q).target :=
        hVU.trans hUc
      obtain ⟨Q,hQ,hzQ,hQV,hgain⟩ :=
        actualOrdinaryCoulomb_local_finite_order_gain G g q z0 (k+1) V hV hVc hzV
      refine ⟨Q,hQ,hzQ,hQV.trans hVU,?_⟩
      intro L F f hL hF hf hflux
      have hFk (r out) : nativeLocalFourierSobolev U (F r out) (k : ℝ) :=
        actualLocalSobolev_order_mono (by exact_mod_cast Nat.le_succ k) (hF r out)
      have hfV (j out) : nativeLocalFourierSobolev V (f j out) ((k+1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one] using
          hprevious L F f hL hFk hf hflux j out
      have hsource (r out) :
          nativeLocalFourierSobolev V (coupledLowerSource L F f r out) ((k+1 : ℕ) : ℝ) :=
        coupledLowerSource_localSobolev V hV _ L F f
          (fun r out j a => (hL r out j a).mono hVU)
          (fun r out => actualLocalSobolev_restrict hVU (hF r out)) hfV r out
      intro j out
      apply hgain (fun j => f j out) (fun r => coupledLowerSource L F f r out)
        (fun j => hfV j out) (fun r => hsource r out) ?_ j
      intro r test ht hc hsub
      exact hflux r out test ht hc (hsub.trans hVU)

#print axioms coupledLowerSource_localSobolev
#print axioms actualNormalCoulomb_local_coupled_lower_gain
#print axioms actualOrdinaryCoulomb_local_coupled_lower_gain
end KnotHolonomy.ContractRevision20261030.ActualCoulombCoupledLowerGain
end
