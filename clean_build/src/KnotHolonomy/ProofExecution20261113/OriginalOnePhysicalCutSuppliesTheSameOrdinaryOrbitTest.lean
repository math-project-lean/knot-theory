import KnotHolonomy.ProofExecution20261113.OriginalOneProtectedRayContradictsTheSameAffineSurgery
import KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeSuppliesTheProjectedOrbitAndAllCompactTangentColumns
import KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
import KnotHolonomy.ProofExecution20261113.OriginalCuttingLastKeepsTheSameProjectedZerosAndRegularArc
import KnotHolonomy.ProofExecution20261113.OriginalFullZeroTraceGivesItsActualEscapingSequenceAndEnergyRows
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1510000000

open TopologicalSpace
open scoped NNReal
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalSmallGaugeAndCoulombSlice KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
attribute [local instance high] actualBothScalarGaugeBorel158
attribute [local instance high] KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows.actualBothEndOperatorTopology158
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows

open OriginalTheActualPhysicalGaugeSuppliesTheProjectedOrbitAndAllCompactTangentColumns

open private projected_equivariance from KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
open private ambient_onto_along_selected_cut from KnotHolonomy.ProofExecution20261113.OriginalCuttingLastKeepsTheSameProjectedZerosAndRegularArc
open OriginalOneProtectedRayContradictsTheSameAffineSurgery

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCutSuppliesTheSameOrdinaryOrbitTest

universe u

private theorem fourth_turn (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] X) (h : ∀ z, R (R (R (R z))) = z) :
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
    let J := R.comp P
    P.comp P = P ∧ J.comp J = -P ∧ P.comp J = J ∧ J.comp P = J := by
  intro P J
  have hp (z : X) : P z = (1/2:ℝ) • (z - R (R z)) := rfl
  have hs (z : X) : R (R (P z)) = -P z := by
    rw [hp, map_smul, map_sub, map_smul, map_sub, h]
    (module)
  have hi (z : X) : P (P z) = P z := by
    rw [hp (P z), hs]
    (module)
  have hc (z : X) : P (R z) = R (P z) := by
    rw [hp, hp, map_smul, map_sub]
  refine ⟨ContinuousLinearMap.ext hi, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro z
    exact (congrArg R ((hc (P z)).trans (congrArg R (hi z)))).trans (hs z)
  · apply ContinuousLinearMap.ext
    intro z
    exact (hc (P z)).trans (congrArg R (hi z))
  · apply ContinuousLinearMap.ext
    intro z
    exact congrArg R (hi z)

private theorem high_native_second_countable {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (hGeom : S.GeometryConditions) :
    SecondCountableTopology ↥(originalNativeSobolevSubmodule S 1 S.order) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.completion.ambientSecondCountable
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : IsLocallyFiniteMeasure S.measure :=
    actual_native_metric_volume_is_locally_finite
      S.completion S.metricData.metric S.measure hGeom.volume
  let _ : SigmaFinite S.measure := inferInstance
  let _ : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let _ : MeasureTheory.IsSeparable S.measure := inferInstance
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology
      (ASDDomains.JetSpace (G := S.completion) S.measure 1 S.order) := inferInstance
  infer_instance

private theorem surgery_on_large_quotient :
    ∀ {W X Y V : Type} {Q : Type u}
      [NormedAddCommGroup W]
      [NormedSpace ℝ W]
      [CompleteSpace W]
      [NormedAddCommGroup X]
      [InnerProductSpace ℝ X]
      [CompleteSpace X]
      [SecondCountableTopology X]
      [NormedAddCommGroup Y]
      [InnerProductSpace ℝ Y]
      [CompleteSpace Y]
      [NormedAddCommGroup V]
      [InnerProductSpace ℝ V]
      [CompleteSpace V]
      [TopologicalSpace Q]
      [T2Space Q]
      (proj : X → Q)
      (M : Set Q)
      (b : Q)
      (q : Y →L[ℝ] V)
      (Ad : (X → X) → Prop)
      (A : (X → X) → Y →ₗ[ℝ] Y),
    (Continuous proj) →
    (IsOpenMap proj) →
    (∀ F, Ad F → ∀ z, proj (F z) = proj z) →
    (∀ y z, proj y = proj z → ∃ F, Ad F ∧ F y = z) →
    (Ad id) →
    (∀ F H, Ad F → Ad H → Ad (F ∘ H)) →
    (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) →
    (∀ F, Ad F → ∃ L : X →ₗ[ℝ] X, ∀ y z, F (y+z) = F y + L z) →
    (∀ F, Ad F → ContDiff ℝ ∞ F) →
    (A id = LinearMap.id) →
    (∀ F H, Ad F → Ad H → A (F ∘ H) = (A F).comp (A H)) →
    ∀ (B : X →L[ℝ] X →L[ℝ] Y),
    (∀ F, Ad F → ∀ L : X →ₗ[ℝ] X, (∀ y z, F (y+z) = F y + L z) →
       ∀ p z, A F (B p z) = B (L p) (L z)) →
    (∀ p z, q (B p z) = 0) →
    (Function.Surjective proj) →
    (proj 0 = b) →
    (IsCompact M) →
    (b ∈ M) →
    ∀ (π₀ : Y →L[ℝ] q.ker)
      (F : X → Y)
      (Ω : Set X),
    (IsOpen Ω) →
    (proj ⁻¹' M ⊆ Ω) →
    (ContDiffOn ℝ ∞ F Ω) →
    (∀ x, π₀ (F x) = 0 ↔ proj x ∈ M) →
    (∀ (k : ℕ) (c : Fin k → X → Y),
      (∀ j x, q (c j x) = 0) →
      (∀ j L, Ad L → ∀ x, c j (L x) = A L (c j x)) →
      ∀ r : Fin k → ℝ,
      let z := fun x => π₀ (F x) + ∑ j, r j • π₀ (c j x)
      ∀ L, Ad L → ∀ x, (z (L x)).val = A L (z x).val ∧
        (z (L x) = 0 ↔ z x = 0)) →
    ∀ (free : X → Prop),
    (∀ m ∈ M, m ≠ b → ∃ x, proj x = m ∧ π₀ (F x) = 0 ∧ free x) →
    ∀ (s : NNReal → X)
      (d : NNReal),
    (0 < d) →
    (s 0 = 0) →
    (ContinuousAt s 0) →
    (∀ᶠ t in 𝓝 (0:NNReal), 0 < t → free (s t)) →
    (InjOn (proj ∘ s) (Iic d)) →
    (IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}) →
    ∀ (ray : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}),
    (∀ t, (ray t).val.val = proj (s t.val)) →
    (∀ᶠ x in 𝓝 0, Function.Surjective (π₀.comp (fderiv ℝ F x))) →
    ∀ (dA : W →L[ℝ] X)
      (br : W →L[ℝ] X →L[ℝ] X)
      (P J : X →L[ℝ] X)
      (H : W →L[ℝ] (X × ℝ) →L[ℝ] (X × ℝ)),
    (∀ ξ p, H ξ p = (br ξ p.1 - p.2 • dA ξ, 0)) →
    (P.comp P = P) →
    (J.comp J = -P) →
    (P.comp J = J) →
    (J.comp P = J) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P + Real.sin (2 * r) • J
    let a := fun (ξ : W) (z : X) => (@NormedSpace.exp ((X × ℝ) →L[ℝ] (X × ℝ)) _ _
          (@NonUnitalSeminormedRing.toIsTopologicalRing ((X × ℝ) →L[ℝ] (X × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((X × ℝ) →L[ℝ] (X × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (X × ℝ))))) (H ξ) (z, 1)).1
    let orbit := fun (p : W × ℝ) (z : X) => a p.1 (rot p.2 z)
    let j := (2 : ℝ) • J
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (rot r)) →
    (∀ x, free x → ∀ L, Ad L → L x = x → ∀ z, L z = z) →
    (∀ x : X, IsClosed {y | ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ L x = y}) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
       ∀ K : X → X, Ad K → K 0 = v → ∀ y : X, ∃ r : ℝ, y = rot r (a ξ (K y))) →
    (∀ x : X, ∀ (L : ℕ → X ≃ₜ X) (u v : ℕ → X),
      (∀ n, Ad (L n) ∧ Ad (L n).symm) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
      (∀ n, L n (u n) = v n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => L (τ n) x) atTop (𝓝 x)) →
    (∀ x ∈ Ω, free x →
      (∀ᶠ p in 𝓝 (0 : W × ℝ), π₀ (F (orbit p x)) = 0) →
      ∃ (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
      (∀ p, U p = br p.1 x - dA p.1 + p.2 • j x) ∧
      (∀ p, e p = R (U p)) ∧
      (∀ z : X, ∃! p, z - U p ∈ R.ker) ∧
      let D := (π₀.comp (fderiv ℝ F x)).comp R.ker.subtypeL
      D.IsFredholm ∧ D.index = 1 ∧
      ∃ (k : ℕ) (p z : Fin k → X), ∀ y : q.ker,
        ∃ (v : R.ker) (c : Fin k → ℝ), y = D v + ∑ i, c i • π₀ (B (p i) (z i))) →
    False := by
  classical
  intro W X Y V Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ proj M b q Ad A hπ hop hfix hact hid hcomp hinv
    haff hsm hI hA B hB hq hsurj hb0 hM hb π₀ F Ω hΩ hMΩ hF hlabels htransport free hrep s d hd
    hs hc hfs hinj horay ray hray honto dA br P J H hH hPP hJJ hPJ hJP rot a G j ha hrot hfree
    hcl hsplit hseq hpoint
  -- The physical spaces are small. Transport the quotient topology along
  -- the range equivalence of a section, including the original ray chart.
  obtain ⟨Q₀, ⟨ι⟩⟩ : ∃ Q₀ : Type, Nonempty (Q ≃ Q₀) :=
    ⟨↥(Set.range (Function.surjInv hsurj)),
      ⟨Equiv.ofInjective _ (Function.injective_surjInv hsurj)⟩⟩
  let _ : TopologicalSpace Q₀ := TopologicalSpace.induced ι.symm inferInstance
  let κ : Q ≃ₜ Q₀ :=
    { toEquiv := ι
      continuous_toFun := by
        apply (continuous_induced_rng (f := ι.symm) (g := ι)).2
        rw [ι.symm_comp_self]
        exact continuous_id
      continuous_invFun := continuous_induced_dom (f := ι.symm) }
  let _ : T2Space Q₀ := κ.t2Space
  let proj₀ : X → Q₀ := κ ∘ proj
  let M₀ : Set Q₀ := κ '' M
  have hmem (x : X) : proj₀ x ∈ M₀ ↔ proj x ∈ M := by
    constructor
    · rintro ⟨m,hm,h⟩
      have hx : m = proj x := κ.injective h
      exact hx ▸ hm
    · exact fun hx => ⟨proj x,hx,rfl⟩
  have hrep₀ : ∀ m ∈ M₀, m ≠ κ b →
      ∃ x, proj₀ x = m ∧ π₀ (F x) = 0 ∧ free x := by
    rintro _ ⟨m,hm,rfl⟩ hne
    obtain ⟨x,hx,hz,hf'⟩ := hrep m hm (fun h => hne (congrArg κ h))
    exact ⟨x,congrArg κ hx,hz,hf'⟩
  let κM : M ≃ₜ M₀ := κ.image M
  let U : Set M := {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d}
  let U₀ : Set M₀ := {z : M₀ | z.val ∈ (proj₀ ∘ s) '' Set.Iio d}
  have hu (z : M) : z ∈ U ↔ κM z ∈ U₀ := by
    constructor
    · rintro ⟨r,hr,h⟩
      exact ⟨r,hr,congrArg κ h⟩
    · rintro ⟨r,hr,h⟩
      exact ⟨r,hr,κ.injective h⟩
  have ho₀ : IsOpen U₀ := by
    apply κM.isOpen_preimage.mp
    rw [show κM ⁻¹' U₀ = U from Set.ext fun z => (hu z).symm]
    exact horay
  let κU : U ≃ₜ U₀ := κM.subtype (p := fun z => z ∈ U) (q := fun z => z ∈ U₀) hu
  let e₀ : Set.Iio d ≃ₜ U₀ := ray.trans κU
  have he₀ (r : Set.Iio d) : (e₀ r).val.val = proj₀ (s r.val) := congrArg κ (hray r)
  have hi₀ : Set.InjOn (proj₀ ∘ s) (Set.Iic d) :=
    fun _ hr _ ht' h => hinj hr ht' (κ.injective h)
  have hMΩ₀ : proj₀ ⁻¹' M₀ ⊆ Ω := fun {x} hx => @hMΩ x ((hmem x).mp hx)
  refine the_same_affine_surgery_cannot_have_just_one_ray.{0}
    (W := W) (X := X) (Y := Y) (V := V) (Q := Q₀)
    proj₀ M₀ (κ b) q Ad A (κ.continuous.comp hπ) (κ.isOpenMap.comp hop)
    (fun L hL z => congrArg κ (hfix L hL z))
    (fun y z h => hact y z (κ.injective h)) hid hcomp hinv haff hsm hI hA B hB hq
    (κ.surjective.comp hsurj) (congrArg κ hb0) (hM.image κ.continuous) ⟨b,hb,rfl⟩
    π₀ F Ω hΩ hMΩ₀ hF (fun x => (hlabels x).trans (hmem x).symm) htransport free hrep₀
    s d hd hs hc hfs hi₀ ho₀ e₀ he₀ honto dA br P J H hH hPP hJJ hPJ hJP
    ha hrot hfree hcl hsplit hseq ?_
  intro x hx hstab hxz
  apply hpoint x hx hstab
  apply Eventually.of_forall
  intro p
  have hz : proj (G p x) = proj x :=
    (hfix _ (ha p.1) (rot p.2 x)).trans (hfix _ (hrot p.2) x)
  apply (hlabels (G p x)).mpr
  rw [hz]
  exact (hlabels x).mp hxz

-- Keep the physical readout and its two zero tests opaque. Only the
-- chosen function and the projection enter the Fredholm/spanning conclusion.
private theorem retained_columns
    {W X Y V : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (q : Y →L[ℝ] V) (π₁ : Y →L[ℝ] q.ker) (j σ : V →L[ℝ] Y)
    (hj : j = σ) (hπ : ∀ y, (π₁ y).val = y - σ (q y))
    (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Fraw F : X → Y) (heq : Fraw = F) (Ω : Set X)
    (dA : W →L[ℝ] X) (bracket : W →L[ℝ] X →L[ℝ] X)
    (velocity : X →L[ℝ] X) (orbit : W × ℝ → X → X) (free : X → Prop)
    (other : (Y →L[ℝ] q.ker) → Prop) (zeroRow almostRow : Y → Prop)
    (hpoint : ∀ x ∈ Ω,
        let A := fderiv ℝ Fraw x
        q (Fraw x) = q (T x) ∧ (∀ v, q (A v) = q (T v)) ∧
        IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) ∧
        (free x →
            ∃ T₀ U : (W × ℝ) →L[ℝ] X,
              (∀ p, T₀ p = -dA p.1) ∧
              (∀ p, U p = bracket p.1 x - dA p.1 + p.2 • velocity x) ∧
              Function.Injective U ∧
                ∃ J₀ : X →L[ℝ] V, FiniteDimensional ℝ J₀.range ∧
                let R := q.comp T + J₀
                ∃ e : (W × ℝ) ≃L[ℝ] V, (∀ p, e p = R (U p)) ∧
                  (∀ v : X, ∃! p : W × ℝ, v - U p ∈ R.ker) ∧
                  ∃ π₀ : Y →L[ℝ] q.ker, (∀ y, (π₀ y).val = y - j (q y)) ∧
                    (∀ y : q.ker, π₀ y.val = y) ∧
                    other π₀ ∧
                    (∀ y : Y, π₀ y = 0 ↔ zeroRow y) ∧
                    (∀ y : Y, π₀ y = 0 ↔ almostRow y) ∧
                    let D := (π₀.comp A).comp R.ker.subtypeL
                    D.IsFredholm ∧ D.index = 1 ∧
                    ((∀ᶠ p in 𝓝 (0 : W × ℝ), zeroRow (Fraw (orbit p x))) →
                      ∃ (m : ℕ) (p z : Fin m → X), ∀ y : q.ker,
                        ∃ (v : R.ker) (c : Fin m → ℝ),
                          y = D v + ∑ i, c i • π₀ (B (p i) (z i))))) :
    ∀ x ∈ Ω, free x →
      (∀ᶠ p in 𝓝 (0 : W × ℝ), π₁ (F (orbit p x)) = 0) →
      ∃ (U : (W × ℝ) →L[ℝ] X) (R : X →L[ℝ] V) (e : (W × ℝ) ≃L[ℝ] V),
      (∀ p, U p = bracket p.1 x - dA p.1 + p.2 • velocity x) ∧
      (∀ p, e p = R (U p)) ∧
      (∀ z : X, ∃! p, z - U p ∈ R.ker) ∧
      let D := (π₁.comp (fderiv ℝ F x)).comp R.ker.subtypeL
      D.IsFredholm ∧ D.index = 1 ∧
      ∃ (k : ℕ) (p z : Fin k → X), ∀ y : q.ker,
        ∃ (v : R.ker) (c : Fin k → ℝ), y = D v + ∑ i, c i • π₁ (B (p i) (z i)) := by
  intro x hx hfree horbit
  obtain ⟨_,U,_,hU,_,J₀,_,e,he,huniq,π₀,hπ₀,_,_,hzero,_,hD,hindex,hspan⟩ :=
    (hpoint x hx).2.2.2 hfree
  have hp : π₀ = π₁ := by
    apply ContinuousLinearMap.ext
    intro y
    apply Subtype.ext
    exact (hπ₀ y).trans ((congrArg (fun c : V →L[ℝ] Y => y - c (q y)) hj).trans (hπ y).symm)
  have hrow : ∀ᶠ p in 𝓝 (0 : W × ℝ), zeroRow (Fraw (orbit p x)) := by
    refine horbit.mono fun p hz => (hzero (Fraw (orbit p x))).mp ?_
    rw [hp, heq]
    exact hz
  refine ⟨U, q.comp T + J₀, e, hU, he, huniq, ?_⟩
  rw [← hp, ← heq]
  exact ⟨hD, hindex, hspan hrow⟩

/-- Actual physical-to-atlas invocation. The scalar projection, vertical
    correction and base representative are the ones chosen before the cut. -/
theorem the_selected_regular_arc_and_physical_rows_contradict_one_another :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S → S.OriginalDomainGaugeAdmissionOutput →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let NativeX := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : NativeX p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : NativeX p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let m := S.order;
        let X := NativeX 1 m;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (jEnd : Tensor 0), SmoothTensor ad jEnd → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 jEnd →
          (∀ p : P, ‖jEnd p 0‖ = 1) → ∀ aH : X, Phys 1 m aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let Rend := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let cutoff := fun (e : Bool) (q : P) => @ite ℝ (q ∈ Rend e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => cutoff true q • jEnd q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (NativeX 0 (m+1) × ℝ) →L[ℝ] X)
    (bracket : (NativeX 0 (m+1) × ℝ) →L[ℝ] X →L[ℝ] X)
    (H : (NativeX 0 (m+1) × ℝ) →L[ℝ] ((X × ℝ) →L[ℝ] (X × ℝ))),
    (∀ (u : Core 0 (m+1)) (x : NativeX 0 (m+1)), x.val = coreJet 0 (m+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 m (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : NativeX 0 (m+1) × ℝ) (a : X) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (m+1) z.1 (x - z.2 • cR) → Phys 1 m a y →
      ∃ b : Tensor 1, Phys 1 m (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl →
      (∀ (a : X) (t : Tensor 1), Phys 1 m a t → read (incl a) (β+t)) →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let Hread := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] Hread)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (jEnd q 0) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
  ∀ (B : X →L[ℝ] X →L[ℝ] Y)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let Ecut := fun x => χ x • L (i x)
  ∀ (G₁ : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G₁ t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G₁ t = V₁ t (Ecut (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x)) →

    ∀ T : X →L[ℝ] Y,
    let F := fun z => T z + (1/2:ℝ) • B z z + G₁ z
    ∀ (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ∀ f : V, 0 < Λ f →
      ∀ E₀ : W ≃L[ℝ] Λ.ker,
      (∀ w, q (T (dA w)) = -(E₀ w).val) →

    IsClosed (Y : Set (ASDLinearization.TargetSpace μ m)) →
    ∀ (σ : V →L[ℝ] Y) (π₁ : Y →L[ℝ] q.ker),
      (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) →
      (∀ z, (π₁ z).val = z - σ (q z)) →
    let f₀ := fun x => (T - σ.comp (q.comp T)) x + (1/2:ℝ) • B x x
    let Ad := fun A : X → X => ∃ u, ∀ z, inter u (incl z) (incl (A z))
    let free := fun x : X => ∀ u, inter u (incl x) (incl x) → central u
    ∀ (Q : Type u) [TopologicalSpace Q] [T2Space Q]
      (proj : X → Q) (A : (X → X) → Y →ₗ[ℝ] Y),
      Function.Surjective proj → IsOpenMap proj → Continuous proj →
      (∀ x z, proj x = proj z ↔ S.Equivalent (incl x) (incl z)) →
      (∀ y z, proj y = proj z → ∃ H, Ad H ∧ H y = z) →
      (∀ H, Ad H → ∀ z, proj (H z) = proj z) →
      Ad id → (∀ H K, Ad H → Ad K → Ad (H ∘ K)) →
      (∀ H, Ad H → ∃ K, Ad K ∧ K ∘ H = id ∧ H ∘ K = id) →
      (∀ H, Ad H → ∃ U : X →ₗ[ℝ] X, ∀ x z, H (x+z) = H x + U z) →
      (∀ H, Ad H → ContDiff ℝ ∞ H) →
      A id = LinearMap.id →
      (∀ H K, Ad H → Ad K → A (H ∘ K) = (A H).comp (A K)) →
      (∀ H, Ad H → Function.Injective (A H)) →
      (∀ H, Ad H → ∀ x, A H (f₀ x) = f₀ (H x)) →
      (∀ H, Ad H → ∀ U : X →ₗ[ℝ] X, (∀ x z, H (x+z) = H x + U z) →
        ∀ p z, A H (B p z) = B (U p) (U z)) →
      (∀ H, Ad H → ∀ x, G₁ (H x) = A H (G₁ x)) →
      (∀ x, q (G₁ x) = 0) →
      (∀ x, q (Tcorr x) = q (T x)) →
    ∀ t : ℝ, 0 < t →
      (∀ᶠ x in 𝓝 (0:X), χ x = 1) →
      (∀ x ∈ {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0},
        G₁ x = χ x • L (i x)) →
    ∀ M : Set Q, IsCompact M → proj 0 ∈ M → proj ⁻¹' M ⊆ Ω →
      (∀ x, π₁ (F x) = 0 ↔ proj x ∈ M) →
      (∀ m ∈ M, m ≠ proj 0 → ∃ x, proj x = m ∧ π₁ (F x) = 0 ∧ free x) →
    ∀ (s : NNReal → X) (d : NNReal), 0 < d → s 0 = 0 → ContinuousAt s 0 →
      (∀ᶠ r in 𝓝 (0:NNReal), 0 < r → free (s r)) →
      Set.InjOn (proj ∘ s) (Set.Iic d) →
      IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d} →
    ∀ e : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d},
      (∀ r, (e r).val.val = proj (s r.val)) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (rot r)) →
    (∀ x, free x → ∀ L, Ad L → L x = x → ∀ z, L z = z) →
    (∀ x : X, IsClosed {y | ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ L x = y}) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
       ∀ K : X → X, Ad K → K 0 = v → ∀ y : X, ∃ r : ℝ, y = rot r (a ξ (K y))) →
    (∀ x : X, ∀ (L : ℕ → X ≃ₜ X) (u v : ℕ → X),
      (∀ n, Ad (L n) ∧ Ad (L n).symm) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
      (∀ n, L n (u n) = v n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => L (τ n) x) atTop (𝓝 x)) →
    False := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref μ ad Tan TanMap AdjMap hGeom hM hDom hRegular
    Tensor Core coreJet NativeX enc Phys m X β DA jEnd hj hOrb hj0 aH haH
    endMap height domain Rend cutoff cR hcR dA bracket H hGrad hBracket hH read incl hi hiInj hIncl
    inter central Y hY V Hread Aall targetFrame hinj hread W
    δ ρ hδ w₀ R₁ P₁ J₁ hfour hρ B L pairs hp hL hB hsym χ hχ
    i Ecut G₁ Ω hΩ hlocal T F q Λ Tcorr hq hqB hFred hidx hcorr hrange
    f hf E₀ hd hYclosed σ π₁ hσ hπ f₀ Ad free Q _ _ proj A
    hsurj hop hproj _heq hact hfix hid hcomp hinv haff hsm hI hA hAi hf₀ hcarry hG hqG hcol
    t ht hone hown M hMc hMb hMΩ hlabels hrep s d hd' hs hc hfr hi' horay e he
    rot a ha hrot hfree hcl hsplit hseq
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : CompleteSpace ↥X :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 1 m)
  let _ : CompleteSpace ↥V :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 0 (m-1))
  let _ : CompleteSpace ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 0 (S.order + 1))

  let _ : CompleteSpace Y := hYclosed.isComplete.completeSpace_coe
  let _ : SecondCountableTopology ↥X := high_native_second_countable S hGeom
  have rows :=
    the_actual_physical_gauge_supplies_the_projected_orbit_and_all_compact_tangent_columns
      S hGeom hM hDom hRegular β DA jEnd hj hOrb hj0 aH haH hcR dA bracket H
      hGrad hBracket hH incl hi hiInj hIncl Y hY Aall targetFrame hinj hread
      δ ρ hδ hfour hρ B L pairs hp hL hB hsym χ hχ G₁ Ω hΩ hlocal T
      (1/2:ℝ) (fun _ => 1) contDiffOn_const q Λ Tcorr hq hqB hFred hidx hcorr hrange f hf E₀ hd
  let j : V →L[ℝ] Y := rows.choose
  have hdata := rows.choose_spec
  have hje : j = σ := ContinuousLinearMap.ext fun v =>
    Subtype.ext ((hdata.1 v).trans (hσ v).symm)
  let Fraw : X → Y := fun z => T z + (1/2:ℝ) • B z z + (1:ℝ) • G₁ z
  have heqF : Fraw = F := funext fun z =>
    congrArg (fun y : Y => T z + (1/2:ℝ) • B z z + y) (one_smul ℝ (G₁ z))
  have hF : ContDiffOn ℝ ∞ F Ω :=
    Eq.mp (congrArg (fun f : X → Y => ContDiffOn ℝ ∞ f Ω) heqF) hdata.2.2.1
  have hπid (y : q.ker) : π₁ y.val = y := by
    apply Subtype.ext
    rw [hπ,show q y.val = 0 from y.property,map_zero,sub_zero]
  have honto := ambient_onto_along_selected_cut
    T Tcorr B q π₁ hπid Λ hrange L hcorr hcol t ht G₁ χ hone hown
    ((hF.contDiffAt (hΩ.mem_nhds (hMΩ hMb))).of_le (by simp))
  have htransport :=
    (projected_equivariance q σ π₁ hπ T B G₁ hqB hqG Ad A hAi hG hf₀).2.2.2
  have ht4 := fourth_turn X R₁ hfour
  let other : (Y →L[ℝ] q.ker) → Prop := fun projY =>
    ∀ y : Y, (projY y).val.val = WithLp.toLp 2 (0, (WithLp.ofLp y.val).2)
  let zeroRow : Y → Prop := fun y => (WithLp.ofLp y.val).2 0 = 0
  let almostRow : Y → Prop := fun y =>
    ∀ᵐ p ∂S.measure, (WithLp.ofLp (targetFrame p (Aall y p))).2 = 0
  let orbit : W × ℝ → X → X := fun p z => a p.1 (rot p.2 z)
  have hcolumns := retained_columns (W := W) (X := ↥X) (Y := ↥Y) (V := ↥V)
    q π₁ j σ hje hπ T B Fraw F heqF Ω dA bracket ((2:ℝ) • J₁)
    orbit free other zeroRow almostRow hdata.2.2.2
  exact surgery_on_large_quotient.{u}
    (W := W) (X := ↥X) (Y := ↥Y) (V := ↥V) (Q := Q)
    proj M (proj 0) q Ad A hproj hop hfix hact hid hcomp hinv haff hsm hI hA B hcarry hqB
    hsurj rfl hMc hMb π₁ F Ω hΩ hMΩ hF hlabels htransport free hrep
    s d hd' hs hc hfr hi' horay e he honto dA bracket P₁ J₁ H hH
    ht4.1 ht4.2.1 ht4.2.2.1 ht4.2.2.2 ha hrot hfree hcl hsplit hseq hcolumns

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let _TanMap := Model 4 →L[ℝ] Model 4;
  let _AdjMap := ad →L[ℝ] ad;
  S.GeometryConditions →
  Measured S → S.OriginalDomainGaugeAdmissionOutput →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let NativeX := originalNativeSobolevSubmodule S;
      let enc (p k : ℕ) (x : NativeX p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val, (Set.ext_iff.mp
          (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k) x.val).mp x.property⟩;
      let Phys := fun (p k : ℕ) (x : NativeX p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let m := S.order;
        let X := NativeX 1 m;
        ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
              (ASDAdjoint.addToConnection E Aref β))
          (jEnd : Tensor 0), SmoothTensor ad jEnd → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 jEnd →
          (∀ p : P, ‖jEnd p 0‖ = 1) → ∀ aH : X, Phys 1 m aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let Rend := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let cutoff := fun (e : Bool) (q : P) => @ite ℝ (q ∈ Rend e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => cutoff true q • jEnd q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (NativeX 0 (m+1) × ℝ) →L[ℝ] X)
    (bracket : (NativeX 0 (m+1) × ℝ) →L[ℝ] X →L[ℝ] X)
    (H : (NativeX 0 (m+1) × ℝ) →L[ℝ] ((X × ℝ) →L[ℝ] (X × ℝ))),
    (∀ (u : Core 0 (m+1)) (x : NativeX 0 (m+1)), x.val = coreJet 0 (m+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, Phys 1 m (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : NativeX 0 (m+1) × ℝ) (a : X) (x : Tensor 0) (y : Tensor 1),
      Phys 0 (m+1) z.1 (x - z.2 • cR) → Phys 1 m a y →
      ∃ b : Tensor 1, Phys 1 m (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl →
      (∀ (a : X) (t : Tensor 1), Phys 1 m a t → read (incl a) (β+t)) →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
    let Hread := Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure;
    ∀ (Aall : Y →L[ℝ] Hread)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let W := ↥(originalNativeSobolevSubmodule S 0 (S.order + 1)) × ℝ;
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : S.bundle.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (jEnd q 0) s) ∧
      (central (δ w) ↔ w = 1 ∨ w = -1) ∧
      (∀ z, inter (δ w) (incl z) (incl (ρ w z)))) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩;
    let R₁ := ρ w₀;
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁);
    let J₁ := R₁.comp P₁;
    (∀ z, R₁ (R₁ (R₁ (R₁ z))) = z) →
    (∀ w : ℂ, ‖w‖ = 1 → ∀ z,
      ρ w z = z - P₁ z + (w*w).re • P₁ z + (w*w).im • J₁ z) →
  ∀ (B : X →L[ℝ] X →L[ℝ] Y)
    (L : WithLp 2 (X × ℝ) →L[ℝ] Y) (pairs : List (Y × Y)),
  (∀ p ∈ pairs, ∃ a z : X, P₁ a = 0 ∧ p = (-B a (J₁ z), B a (P₁ z))) →
  (∀ v, L v ∈ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) →
  (∀ p, IsCompactOperator (B p : X → Y)) →
  (∀ p q, B p q = B q p) →
  ∀ (χ : X → ℝ), ContDiff ℝ ∞ χ →
  let i := fun x : X => WithLp.toLp 2 (x, (0 : ℝ))
  let Ecut := fun x => χ x • L (i x)
  ∀ (G₁ : X → Y) (Ω : Set X), IsOpen Ω →
    (∀ x ∈ Ω, (∀ᶠ t in 𝓝 x, G₁ t = 0) ∨
      ∃ (f : X → X) (U : X → X →ₗ[ℝ] X) (V₁ : X → Y →ₗ[ℝ] Y),
        (∀ᶠ t in 𝓝 x, ∀ p q, V₁ t (B p q) = B (U t p) (U t q)) ∧
        (∀ᶠ t in 𝓝 x, G₁ t = V₁ t (Ecut (f t))) ∧
        ContDiffAt ℝ ∞ f x ∧
        (∀ z : X, ContDiffAt ℝ ∞ (fun t => U t z) x)) →

    ∀ T : X →L[ℝ] Y,
    let F := fun z => T z + (1/2:ℝ) • B z z + G₁ z
    ∀ (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ) (Tcorr : X →L[ℝ] Y),
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      (∀ p z, q (B p z) = 0) →
      T.IsFredholm → T.index = 1 →
      (∀ v, Tcorr v = T v + L (i v)) →
      Tcorr.range = (Λ.comp q).ker →
      ∀ f : V, 0 < Λ f →
      ∀ E₀ : W ≃L[ℝ] Λ.ker,
      (∀ w, q (T (dA w)) = -(E₀ w).val) →

    IsClosed (Y : Set (ASDLinearization.TargetSpace μ m)) →
    ∀ (σ : V →L[ℝ] Y) (π₁ : Y →L[ℝ] q.ker),
      (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) →
      (∀ z, (π₁ z).val = z - σ (q z)) →
    let f₀ := fun x => (T - σ.comp (q.comp T)) x + (1/2:ℝ) • B x x
    let Ad := fun A : X → X => ∃ u, ∀ z, inter u (incl z) (incl (A z))
    let free := fun x : X => ∀ u, inter u (incl x) (incl x) → central u
    ∀ (Q : Type u) [TopologicalSpace Q] [T2Space Q]
      (proj : X → Q) (A : (X → X) → Y →ₗ[ℝ] Y),
      Function.Surjective proj → IsOpenMap proj → Continuous proj →
      (∀ x z, proj x = proj z ↔ S.Equivalent (incl x) (incl z)) →
      (∀ y z, proj y = proj z → ∃ H, Ad H ∧ H y = z) →
      (∀ H, Ad H → ∀ z, proj (H z) = proj z) →
      Ad id → (∀ H K, Ad H → Ad K → Ad (H ∘ K)) →
      (∀ H, Ad H → ∃ K, Ad K ∧ K ∘ H = id ∧ H ∘ K = id) →
      (∀ H, Ad H → ∃ U : X →ₗ[ℝ] X, ∀ x z, H (x+z) = H x + U z) →
      (∀ H, Ad H → ContDiff ℝ ∞ H) →
      A id = LinearMap.id →
      (∀ H K, Ad H → Ad K → A (H ∘ K) = (A H).comp (A K)) →
      (∀ H, Ad H → Function.Injective (A H)) →
      (∀ H, Ad H → ∀ x, A H (f₀ x) = f₀ (H x)) →
      (∀ H, Ad H → ∀ U : X →ₗ[ℝ] X, (∀ x z, H (x+z) = H x + U z) →
        ∀ p z, A H (B p z) = B (U p) (U z)) →
      (∀ H, Ad H → ∀ x, G₁ (H x) = A H (G₁ x)) →
      (∀ x, q (G₁ x) = 0) →
      (∀ x, q (Tcorr x) = q (T x)) →
    ∀ t : ℝ, 0 < t →
      (∀ᶠ x in 𝓝 (0:X), χ x = 1) →
      (∀ x ∈ {x | x ∈ Metric.closedBall (0:X) t ∧ q (T x) = 0},
        G₁ x = χ x • L (i x)) →
    ∀ M : Set Q, IsCompact M → proj 0 ∈ M → proj ⁻¹' M ⊆ Ω →
      (∀ x, π₁ (F x) = 0 ↔ proj x ∈ M) →
      (∀ m ∈ M, m ≠ proj 0 → ∃ x, proj x = m ∧ π₁ (F x) = 0 ∧ free x) →
    ∀ (s : NNReal → X) (d : NNReal), 0 < d → s 0 = 0 → ContinuousAt s 0 →
      (∀ᶠ r in 𝓝 (0:NNReal), 0 < r → free (s r)) →
      Set.InjOn (proj ∘ s) (Set.Iic d) →
      IsOpen {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d} →
    ∀ e : Set.Iio d ≃ₜ {z : M | z.val ∈ (proj ∘ s) '' Set.Iio d},
      (∀ r, (e r).val.val = proj (s r.val)) →
    let rot := fun r : ℝ =>
      ContinuousLinearMap.id ℝ X + (Real.cos (2 * r) - 1) • P₁ + Real.sin (2 * r) • J₁
    let a := fun (ξ : W) (z : X) => (NormedSpace.exp (H ξ) (z, 1)).1
    (∀ ξ, Ad (a ξ)) → (∀ r, Ad (rot r)) →
    (∀ x, free x → ∀ L, Ad L → L x = x → ∀ z, L z = z) →
    (∀ x : X, IsClosed {y | ∃ L : X ≃ₜ X, Ad L ∧ Ad L.symm ∧ L x = y}) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
       ∀ K : X → X, Ad K → K 0 = v → ∀ y : X, ∃ r : ℝ, y = rot r (a ξ (K y))) →
    (∀ x : X, ∀ (L : ℕ → X ≃ₜ X) (u v : ℕ → X),
      (∀ n, Ad (L n) ∧ Ad (L n).symm) →
      Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
      (∀ n, L n (u n) = v n) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Tendsto (fun n => L (τ n) x) atTop (𝓝 x)) →
    False := the_selected_regular_arc_and_physical_rows_contradict_one_another.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCutSuppliesTheSameOrdinaryOrbitTest
