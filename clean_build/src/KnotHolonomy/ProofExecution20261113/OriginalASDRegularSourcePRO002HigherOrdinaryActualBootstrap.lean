import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryConnectionWeakProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryReferenceForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain

-- Preserved proof fragment: OriginalASDRegularSourcePRO002HigherOrdinaryActualQForcing

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherOrdinaryTargetWeakForcing
open OriginalASDRegularSourcePRO002HigherActualEquationForcing
open OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryActualQForcing
universe u v

/-- The original stationary and moving Hessian smoothing maps, the same Q
solution, and the same literal low target read produce exactly the physical
H^k forcing Rlow(IY(Pa x)). The supplied current native lift is retained.
No replacement local equation, frame premise, or high admission is introduced. -/
theorem same_actual_Q_solution_has_the_same_ordinary_physical_linearized_forcing :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Aref := S.reference.val.val;
  let vol := (volume : Measure (Model 4));
  let V := Model 4;
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := AdjointTensorChartReadout.chartDomain E J a₀;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
    let ΩO := c.source ∩ c ⁻¹' (coord '' O);
    let flat := vol.restrict O;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
    Uhat ⊆ coord ⁻¹' U →
    ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
    Measure.map qMap phys = μ.restrict ΩO →
    let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : V) =>
      (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
        b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p);
    ∀ (hcolor : Module.finrank ℝ ad = 3)
      (TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
      (hTY : (TY : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref 1)
      (Rlow : TY →L[ℝ] Lp Twelve 2 flat),
      (∀ (b0 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0)
        (b2 : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 2 0) (y : TY),
        y.val = WithLp.toLp 2
          (ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0 b0,
           ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 0 b2) →
        (fun z => Rlow y z) =ᵐ[flat] fun z =>
          scalarReadTwelve hcolor (lit 0 b0.val.val z) +
            twoReadTwelve hcolor (lit 2 b2.val.val z)) →
      let Y := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ;
      let XT := fun r => ASDLinearization.SourceSpace μ r;
      let YT := fun r => ASDLinearization.TargetSpace μ r;
      ∀ (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m)
        (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (SX1 : Submodule ℝ (XT 1)) (SXk : Submodule ℝ (XT k))
        (IX : X ≃L[ℝ] SX1) (IY : Y ≃L[ℝ] TY)
        (value : X →L[ℝ] Y) (Pa : X →L[ℝ] Y) (Zlin : Y →L[ℝ] Y)
        (Omega : ℕ → X →L[ℝ] Y) (body : ℕ → X → P → EuclideanSpace ℝ (Fin 12)),
        (∀ j x, (fun q => Omega j x q) =ᵐ[μ] body j x) →
        Summable (fun j => ‖Omega j‖) →
        ∀ (Zk Ωk : SXk →L[ℝ] YT (k+1)),
          (∀ z : SXk,
            Zk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref (k+1) ∧
            Ωk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref (k+1)) →
          (∀ (z : SXk) (x : X),
            actualOriginalJetRestriction S 1 1 k hk z.val = (IX x : XT 1) →
            actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Zk z) =
              (IY (Zlin (value x)) : YT 1) ∧
            ∃ fΩ : Y,
              actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Ωk z) = (IY fΩ : YT 1) ∧
              (fun q => fΩ q) =ᵐ[μ] fun q => ∑' j, body j x q) →
          ∀ (z : SXk) (x : X) (fm : YT m) (f : Y),
            actualOriginalJetRestriction S 1 1 k hk z.val = (IX x : XT 1) →
            fm ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref m →
            actualOriginalTargetJetRestriction S 1 m (by omega) fm = (IY f : YT 1) →
            (Pa + Zlin.comp value + ∑' j, Omega j) x = f →
            ∃ jets : List (Fin 4) → Lp Twelve 2 flat,
              OrderedWeakJets O k jets ∧ jets [] = Rlow (IY (Pa x)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad hGeom
  intro Aref vol V b d hWeight hWeightPos a₀ L Uhat O c coord qMap U jac ρ ΩO flat phys
  intro hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured dir fiber
    lit hcolor TY hTY Rlow hRlow Y XT YT m k hk hkm X _ _ SX1 SXk IX IY
    value Pa Zlin Omega body hOmega hSum Zk Ωk hMem hLow z x fm f hzx hfm hLowF hQ
  let F : YT (k+1) :=
    actualOriginalTargetJetRestriction S (k+1) m (by omega) fm - Zk z - Ωk z
  obtain ⟨h0,h2,hRestr⟩ :=
    same_actual_Q_solution_has_original_higher_jets_for_its_local_linearized_forcing
      S m k hk hkm X SX1 TY SXk IX IY value Pa Zlin Omega body hOmega hSum
        Zk Ωk hMem hLow z x fm f hzx hfm hLowF hQ
  let f0 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k :=
    ⟨(WithLp.ofLp F).1,h0⟩
  let f2 : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 2 k :=
    ⟨(WithLp.ofLp F).2,h2⟩
  have hSameLow : (IY (Pa x)).val = WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) := hRestr.symm
  exact same_original_higher_target_components_have_the_same_low_physical_forcing
    S hGeom hWeight hWeightPos a₀ L Uhat O hUhat hO hCompact hClosure hChartSub
      hρ hρpos hMeasured hcolor TY hTY Rlow hRlow k f0 f2 (IY (Pa x)) hSameLow

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryActualQForcing

end -- closes the preserved fragment noncomputable section

-- Preserved proof fragment: OriginalASDRegularSourcePRO002HigherOrdinaryRoughPhysicalGain

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
open OriginalASDRegularSourcePRO002HigherOrdinaryConnectionWeakProduct
open OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
open OriginalASDRegularSourcePRO002HigherOrdinaryReferenceForcing
open OriginalASDRegularSourcePRO002HigherOrdinarySmoothReferenceGain
open private smooth_principal from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughPhysicalGain
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev I := Fin 3 × Fin 4
abbrev C := EuclideanSpace ℝ I
abbrev End := C →L[ℝ] C
abbrev G4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev Slots (O : Set V) := List (Fin 4) → Lp C 2 ((volume : Measure V).restrict O)

/-- A literal rough physical row gains one physical weak order. The connection
is used only through its actual H^s words, s>=4. The original current H^k words
and forcing are retained, the same kappa product is subtracted, and the same
smooth-reference row is bootstrapped. The conclusion is local physical
regularity; no native approximation or admission is asserted here. -/
theorem same_actual_rough_physical_row_raises_the_current_weak_order
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∃ δ > 0, ∀ (U : Set V) (g : V → G4)
      (Γ : V → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (Aref : V → Fin 3 → Fin 4 → ℝ) (φ ρ t : V → ℝ),
      IsOpen U →
      U ⊆ {x : V | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi} →
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ Γ U →
      ContDiffOn ℝ ∞ Aref U → ContDiffOn ℝ ∞ φ U → ContDiffOn ℝ ∞ ρ U →
      ContDiffOn ℝ ∞ t U →
      (∀ x ∈ U, (g x).PosDef ∧ ‖g x - 1‖ < δ ∧ 0 < φ x ∧ 0 < ρ x) →
      ∀ (x0 : V) (R r : ℝ), 0 < r → r < R → Metric.closedBall x0 R ⊆ U →
      ∀ (s k : ℕ), 4 ≤ s → 1 ≤ k → k < s →
      ∀ (a u forcing : Slots (Metric.ball x0 R)),
      OrderedWeakJets (Metric.ball x0 R) s a →
      OrderedWeakJets (Metric.ball x0 R) k u →
      OrderedWeakJets (Metric.ball x0 R) k forcing →
      ((fun x => forcing [] x) =ᵐ[(volume : Measure V).restrict (Metric.ball x0 R)] fun x =>
        (∑ j : Fin 4, principalMatrix (g x) j (u [j] x)) +
          (∑ j : Fin 4, (principalMatrix (g x) j).comp
            (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
              (covariantMatrix κ (Γ x)
                (fun c i => Aref x c i + t x * a [] x (c,i)) j) +
              (fderiv ℝ φ x (EuclideanSpace.single j 1) / φ x) •
                ContinuousLinearMap.id ℝ C)) (u [] x)) →
      ∀ (K K0 : Set V), IsCompact K → K ⊆ Metric.ball x0 r →
      IsCompact K0 → K0 ⊆ interior K →
      ∃ out : Slots (Metric.ball x0 r),
        OrderedWeakJets (Metric.ball x0 r) (k+1) out ∧
          ((fun x => out [] x) =ᵐ[((volume : Measure V).restrict (Metric.ball x0 r)).restrict K0]
            fun x => u [] x) := by
  classical
  obtain ⟨δ,hδ,hGain⟩ :=
    same_original_smooth_reference_physical_rows_raise_the_current_weak_order κ
  refine ⟨δ,hδ,?_⟩
  intro U g Γ Aref φ ρ t hU hUbox hg hΓ hAref hφ hρ ht hData
    x0 R r hr hrR hRU s k hs hk hks a u forcing ha hu hForcing hRow K K0 hK hKO hK0 hK0K
  let O := Metric.ball x0 r
  let Olarge := Metric.ball x0 R
  let flat := (volume : Measure V).restrict O
  have hSmall : O ⊆ Olarge := Metric.ball_subset_ball hrR.le
  have hClosed : IsCompact (closure O) := by
    change IsCompact (closure (Metric.ball x0 r))
    rw [closure_ball x0 hr.ne']
    exact isCompact_closedBall x0 r
  have hOU : closure O ⊆ U :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall hrR.le).trans hRU)
  let restrict := physicalRestriction Olarge O hSmall
  let us : Slots O := fun word => restrict (u word)
  let fs : Slots O := fun word => restrict (forcing word)
  have hus : OrderedWeakJets O k us :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch Olarge O hSmall k u hu
  have hfs : OrderedWeakJets O k fs :=
    same_actual_ordered_weak_jets_restrict_to_the_smaller_patch Olarge O hSmall k forcing hForcing
  have huZero : (fun x => us [] x) =ᵐ[flat] fun x => u [] x :=
    same_physical_restriction_has_the_literal_read Olarge O hSmall (u [])
  have huFirst : ∀ᵐ x ∂flat, ∀ j : Fin 4, us [j] x = u [j] x :=
    eventually_all.2 fun j =>
      same_physical_restriction_has_the_literal_read Olarge O hSmall (u [j])
  have hfZero : (fun x => fs [] x) =ᵐ[flat] fun x => forcing [] x :=
    same_physical_restriction_has_the_literal_read Olarge O hSmall (forcing [])
  have hProductCoeff (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => t x • principalMatrix (g x) j) U := by
    have hPrincipal : ContDiffOn ℝ ∞ (fun x => principalMatrix (g x) j) U :=
      smooth_principal hg (fun x hx => (hData x hx).1) j
    exact ht.smul hPrincipal
  have hEach (j : Fin 4) : ∃ product : Slots O,
      OrderedWeakJets O k product ∧
        ((fun x => product [] x) =ᵐ[flat] fun x =>
          t x • principalMatrix (g x) j (connectionAction κ j (a [] x) (us [] x))) := by
    obtain ⟨product,hp,hp0⟩ :=
      same_original_twelve_coordinate_connection_product_retains_the_current_weak_order
        κ j x0 R r hr hrR (hRU.trans hUbox) U hU hRU
        (fun x => t x • principalMatrix (g x) j) (hProductCoeff j) s k hs hks a u ha hu
    refine ⟨product,hp,?_⟩
    filter_upwards [hp0,huZero] with x hx hu0
    rw [hu0]
    exact hx
  choose product hProducts hProductZero using hEach
  have hLocalRow : (fun x => fs [] x) =ᵐ[flat] fun x =>
      (∑ j : Fin 4, principalMatrix (g x) j (us [j] x)) +
        (∑ j : Fin 4, (principalMatrix (g x) j).comp
          (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
            (covariantMatrix κ (Γ x) (fun c i => Aref x c i + t x * a [] x (c,i)) j) +
            (fderiv ℝ φ x (EuclideanSpace.single j 1) / φ x) •
              ContinuousLinearMap.id ℝ C)) (us [] x) := by
    have hMon : flat ≤ (volume : Measure V).restrict Olarge :=
      Measure.restrict_mono hSmall le_rfl
    filter_upwards [ae_mono hMon hRow,hfZero,huZero,huFirst] with x hrow hf hu0 hu1
    rw [hf,hu0]
    simp only [hu1]
    exact hrow
  obtain ⟨rhs,hRhs,hRhsWords,hRef⟩ :=
    same_actual_rough_row_has_the_same_reference_forcing_at_the_current_order
      O hClosed k κ Γ Aref (fun j x => principalMatrix (g x) j)
      (fun x j => fderiv ℝ φ x (EuclideanSpace.single j 1) / φ x)
      t (fun x => a [] x) us fs product hfs hProducts hProductZero hLocalRow
  have hRefRow : (fun x => (∑ j : Fin 4, principalMatrix (g x) j (us [j] x)) +
      referenceLower κ g Γ Aref φ x (us [] x)) =ᵐ[flat] fun x => rhs [] x := by
    filter_upwards [hRef] with x hx
    change (∑ j : Fin 4, principalMatrix (g x) j (us [j] x)) +
      referenceLower κ g Γ Aref φ x (us [] x) = rhs [] x at hx
    exact hx
  obtain ⟨D,hD,hStep⟩ := hGain U O g Γ Aref φ ρ hU Metric.isOpen_ball hClosed hOU
    hUbox hg hΓ hAref hφ hρ hData K K0 hK hKO hK0 hK0K k
  obtain ⟨out,hOut,hSame,hBound⟩ := hStep us rhs
    (same_original_ordered_weak_jets_restrict_in_order O 1 k hk us hus) hRhs hRefRow
  refine ⟨out,hOut,?_⟩
  exact hSame.trans (ae_mono Measure.restrict_le_self huZero)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughPhysicalGain

end -- closes the preserved fragment noncomputable section
