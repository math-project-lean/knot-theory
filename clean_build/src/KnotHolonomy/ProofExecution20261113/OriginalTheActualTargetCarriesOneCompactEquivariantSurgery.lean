import KnotHolonomy.ProofExecution20261113.OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff
import KnotHolonomy.ProofExecution20261113.OriginalTheSameQuarterTurnGivesTheFullScalarFreeZeroDisk

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 183000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013.ASDSectors
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm


namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTargetCarriesOneCompactEquivariantSurgery

universe u

theorem the_actual_target_carries_one_compact_equivariant_surgery :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (ρ : ℂ → X →L[ℝ] X),
      Continuous (fun p : Circle × X => ρ p.1 p.2) →
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      let R₁ := ρ w₀
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
      ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
      ∀ (B : X →L[ℝ] X →L[ℝ] Y)
        (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
        (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
      (∀ x z, B x z = B z x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (Λ : V →L[ℝ] ℝ) (q : Y →L[ℝ] V),
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) →
      (∀ x, R₁ (R₁ x) = x → R₁ x = x) →
      let Z := Filter.Germ (ae μ) NativePointRows
      ∀ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
      let K := U.comp Q
      Function.Injective ι →
      (∀ x, ι (T (R₁ x)) = U (ι (T x))) →
      (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) →
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
      let ell := Λ.toLinearMap.comp q.toLinearMap;
      (∀ x, ell (T x) = 0) → 0 < ell f →
      let V₁ := WithLp 2 (X × ℝ)
      ∀ (D : V₁ →L[ℝ] Y) (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, D v = T (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • f) →
      (∀ v : V₁, P' v = WithLp.toLp 2 (P₁ (WithLp.ofLp v).1, 0)) →
      (∀ v : V₁, J' v = WithLp.toLp 2 (J₁ (WithLp.ofLp v).1, 0)) →
      ∀ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) →
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∀ L : V₁ →L[ℝ] Y, IsCompactOperator (L : V₁ → Y) → (∀ v, L v ∈ H) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
      (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
      Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
      (∀ x z, q (B x z) = 0) ∧
      (∀ v, q (L v) = 0) ∧
      ∃ Tcorr : X →L[ℝ] Y, (∀ a, Tcorr a = (D + L) (WithLp.toLp 2 (a, (0 : ℝ)))) ∧
      (∀ a, Tcorr a = T a + L (WithLp.toLp 2 (a, (0 : ℝ)))) ∧
      Tcorr.range = (Λ.comp q).ker ∧ Module.finrank ℝ Tcorr.ker = 2 ∧
      (∀ a, Tcorr a = 0 → P₁ a = a ∧ Tcorr (J₁ a) = 0) ∧
      ∀ b : ℝ,
      let F := fun x => Tcorr x + b • B x x;
      F 0 = 0 ∧ (∀ x, (Λ.comp q) (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F Tcorr 0 ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
      ∃ e : Tcorr.ker ≃L[ℝ] ℂ,
        (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
        ∃ κ : X →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
          ∃ (V : Set X) (ε : NNReal) (ξ : ℂ → X), IsOpen V ∧ 0 ∈ V ∧ 0 < ε ∧
            let D := {k : ℂ | ‖k‖₊ < ε}
            ContinuousOn ξ D ∧ ξ 0 = 0 ∧
            (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
            (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
            (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
            ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : X) r ⊆ V ∧
              ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
                (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
                (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
                (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
                (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) ∧
                let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
                (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
                IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
                (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
                (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
                (∀ w : ℂ, ‖w‖ = 1 → ∀ x, g x = 0 → g (ρ w x) = 0) ∧
                (∀ x, P₁ x = 0 → g x = T x + b • B x x) := by
  intro K disk ν omega S hGeom G P E μ φ j hj g ad m X Tensor enc PhysOne ρ hcont hmul w₀ R₁ rot hrot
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
  intro Y hY V B Aall targetFrame hslots hbr
    hsym T f Λ q hq hfour hfix Z ι U Q K₀ hi hTR hBR P₁ J₁ hform pairs₀ ell hT hpos
    V₁ D P' J' hD hP hJ pairs hpairs targets H L hcpt hL hkill hQ hK hstable hsur hdim
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  let _ : SigmaCompactSpace P := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hclosed : IsClosed (Y : Set (ASDLinearization.TargetSpace S.measure m)) := by
    rw [hY]
    exact isClosed_closure
  let _ : CompleteSpace Y := hclosed.completeSpace_coe
  let _ : CompleteSpace ↥X :=
    Submodule.topologicalClosure.completeSpace (originalCoreJetRangeSubmodule S 1 m)
  obtain ⟨hB, hzeroL, Tcorr, heval, hsum, hrange, hdimT, hstableT, _⟩ :=
    OriginalTheSameQuarterTurnGivesTheFullScalarFreeZeroDisk.the_same_quarter_turn_gives_the_full_scalar_free_zero_disk
      S hGeom j hj ρ hcont hmul hrot Y hY B Aall targetFrame hslots hbr hsym T f Λ q hq
      hfour hfix ι U hi hTR hBR hform hT hpos D P' J' hD hP hJ pairs hpairs L hL
      hkill hQ hK hstable hsur hdim
  have hker (x z : X) : (Λ.comp q) (B x z) = 0 := by
    rw [ContinuousLinearMap.comp_apply, hB, map_zero]
  refine ⟨hB, hzeroL, Tcorr, heval, hsum, hrange, hdimT, hstableT, ?_⟩
  exact OriginalOneCompactQuarterTurnCorrectionSufficesForTheEntireCutoff.one_compact_quarter_turn_correction_suffices_for_the_entire_cutoff
    X Y Z R₁ Tcorr B (Λ.comp q) ι U hi hfour hfix hrange hker hsym hBR
    ρ hcont hmul hform hdimT hstableT f hpos T L hcpt hsum hTR P' J' hP hJ hkill hQ hK
    V q hB hzeroL

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      let m := S.order
      let X := originalNativeSobolevSubmodule S 1 m
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ (ρ : ℂ → X →L[ℝ] X),
      Continuous (fun p : Circle × X => ρ p.1 p.2) →
      (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
      let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
      let R₁ := ρ w₀
      let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        ∀ t : E.Fiber q, (2 : ℂ) • op z t =
          (op x t - op x (op (j q 0) t)) +
            (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
      (∀ x D D', PhysOne x D → PhysOne (R₁ x) D' →
        ∀ᵐ q ∂μ, ∀ v, rot q (D q ![v]) (D' q ![v])) →
      ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Y : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
    let V := originalNativeSobolevSubmodule S 0 (m-1);
      ∀ (B : X →L[ℝ] X →L[ℝ] Y)
        (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
        (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
          (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ad g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →
      (∀ x z, B x z = B z x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (Λ : V →L[ℝ] ℝ) (q : Y →L[ℝ] V),
      (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
      (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) →
      (∀ x, R₁ (R₁ x) = x → R₁ x = x) →
      let Z := Filter.Germ (ae μ) NativePointRows
      ∀ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
      let K := U.comp Q
      Function.Injective ι →
      (∀ x, ι (T (R₁ x)) = U (ι (T x))) →
      (∀ x z, ι (B (R₁ x) (R₁ z)) = U (ι (B x z))) →
      let P₁ := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R₁.comp R₁)
      let J₁ := R₁.comp P₁
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x) →
      let pairs₀ : Set (Y × Y) :=
        {v | ∃ p z : X, P₁ p = 0 ∧ v = (-B p (J₁ z), B p (P₁ z))}
      let ell := Λ.toLinearMap.comp q.toLinearMap;
      (∀ x, ell (T x) = 0) → 0 < ell f →
      let V₁ := WithLp 2 (X × ℝ)
      ∀ (D : V₁ →L[ℝ] Y) (P' J' : V₁ →L[ℝ] V₁),
      (∀ v : V₁, D v = T (WithLp.ofLp v).1 + (WithLp.ofLp v).2 • f) →
      (∀ v : V₁, P' v = WithLp.toLp 2 (P₁ (WithLp.ofLp v).1, 0)) →
      (∀ v : V₁, J' v = WithLp.toLp 2 (J₁ (WithLp.ofLp v).1, 0)) →
      ∀ pairs : List (Y × Y), (∀ p ∈ pairs, p ∈ pairs₀) →
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∀ L : V₁ →L[ℝ] Y, IsCompactOperator (L : V₁ → Y) → (∀ v, L v ∈ H) →
      (∀ v, P' v = 0 → L v = 0) →
      (∀ v, ι (L (P' v)) = Q (ι (L v))) →
      (∀ v, ι (L (J' v)) = K (ι (L v))) →
      (∀ v, (D + L) v = 0 → P' v = v ∧ (D + L) (J' v) = 0) →
      Function.Surjective (D + L) → Module.finrank ℝ (D + L).ker = 2 →
      (∀ x z, q (B x z) = 0) ∧
      (∀ v, q (L v) = 0) ∧
      ∃ Tcorr : X →L[ℝ] Y, (∀ a, Tcorr a = (D + L) (WithLp.toLp 2 (a, (0 : ℝ)))) ∧
      (∀ a, Tcorr a = T a + L (WithLp.toLp 2 (a, (0 : ℝ)))) ∧
      Tcorr.range = (Λ.comp q).ker ∧ Module.finrank ℝ Tcorr.ker = 2 ∧
      (∀ a, Tcorr a = 0 → P₁ a = a ∧ Tcorr (J₁ a) = 0) ∧
      ∀ b : ℝ,
      let F := fun x => Tcorr x + b • B x x;
      F 0 = 0 ∧ (∀ x, (Λ.comp q) (F x) = 0) ∧ ContDiffAt ℝ 1 F 0 ∧ HasFDerivAt F Tcorr 0 ∧
      (∀ w : ℂ, ‖w‖ = 1 → ∀ x, F x = 0 → F (ρ w x) = 0) ∧
      ∃ e : Tcorr.ker ≃L[ℝ] ℂ,
        (∀ w : Circle, ∀ z : ℂ, ρ w (e.symm z).val = (e.symm ((w : ℂ)^2 * z)).val) ∧
        ∃ κ : X →L[ℝ] ℂ, (∀ z, κ (e.symm z).val = z) ∧
          (∀ w : ℂ, ‖w‖ = 1 → ∀ a, κ (ρ w a) = w^2 * κ a) ∧
          ∃ (V : Set X) (ε : NNReal) (ξ : ℂ → X), IsOpen V ∧ 0 ∈ V ∧ 0 < ε ∧
            let D := {k : ℂ | ‖k‖₊ < ε}
            ContinuousOn ξ D ∧ ξ 0 = 0 ∧
            (∀ k ∈ D, ξ k ∈ V ∧ F (ξ k) = 0 ∧ κ (ξ k) = k) ∧
            (∀ a ∈ V, F a = 0 → κ a ∈ D ∧ ξ (κ a) = a) ∧
            (∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ D, ρ w (ξ k) = ξ (w ^ 2 * k)) ∧
            ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : X) r ⊆ V ∧
              ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧
                (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
                (∀ᶠ x in 𝓝 (0 : X), χ x = 1) ∧
                (∀ x, r ≤ ‖x‖ → χ x = 0) ∧
                (∀ w : ℂ, ‖w‖ = 1 → ∀ x, χ (ρ w x) = χ x) ∧
                let g := fun x => T x + b • B x x + χ x • L (WithLp.toLp 2 (x, (0 : ℝ)));
                (∀ x, q (g x) = q (T x)) ∧ (∀ x, g x = 0 → q (T x) = 0) ∧
                IsCompact {x | x ∈ Metric.closedBall (0 : X) r ∧ g x = 0} ∧
                (∀ x ∈ Metric.closedBall (0 : X) r, χ x = 1 → (g x = 0 ↔ κ x ∈ D ∧ ξ (κ x) = x)) ∧
                (∀ x, χ x = 0 → g x = T x + b • B x x) ∧
                (∀ w : ℂ, ‖w‖ = 1 → ∀ x, g x = 0 → g (ρ w x) = 0) ∧
                (∀ x, P₁ x = 0 → g x = T x + b • B x x) := the_actual_target_carries_one_compact_equivariant_surgery.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTargetCarriesOneCompactEquivariantSurgery
