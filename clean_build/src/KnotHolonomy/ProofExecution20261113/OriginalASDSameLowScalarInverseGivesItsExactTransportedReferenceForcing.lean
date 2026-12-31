import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameLowScalarInverseGivesItsExactTransportedReferenceForcing

universe u

set_option linter.style.haveILetI false in
theorem the_same_low_inverse_state_has_the_reference_forcing_in_the_actual_transported_read :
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
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Aref := S.reference.val.val;
  let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
  let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let h := S.order - 1;
  ∀ (X : (k : ℕ) → Submodule ℝ (Jet k)),
    (∀ k, (X k : Set (Jet k)) = Native k) →
    ∀ (loY : X h →L[ℝ] X 0) (L₀ Nref : X 2 →L[ℝ] X 0)
      (gR gRef : ℝ →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0),
      (∀ d : WithLp 2 (X 2 × ℝ), Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
      ∀ (s : Completion.Surface disk),
        let C := S.atlas.charts s;
        let V := Model 4;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let inc : Off → V := Subtype.val;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        let lith := (stdOrthonormalBasis ℝ ad).repr;
        ∀ W : Set V, IsOpen W →
          let vol := (volume : Measure V);
          let phys := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z));
          let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
          ∀ (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys) (y : X h),
            let low := loY y;
            let state := WithLp.ofLp (Rlow.symm low);
            let x := state.1;
            let c := state.2;
            let read := fun (b : X 0) => G₀ (b.val.ofLp 0);
            Nref x = low - gRef c - (gR - gRef) c - (L₀ - Nref) x ∧
            read (Nref x) = read low - read (gRef c) - read ((gR - gRef) c) - read ((L₀ - Nref) x) ∧
            ∀ᵐ z : Off ∂mZ, lith (read (Nref x) z.val) =
              lith (read low z.val) - lith (read (gRef c) z.val) -
                lith (read ((gR - gRef) c) z.val) - lith (read ((L₀ - Nref) x) z.val)
:= by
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






  intro E J g Dref μ ad endMap Aref Jet Native Z h X hX loY L₀ Nref gR gRef Rlow hSplit
    s C V Off inc ρ lith W hW vol phys mZ G₀ y low state x c read
  have hLow : low = L₀ x + gR c :=
    (Rlow.apply_symm_apply low).symm.trans (hSplit (Rlow.symm low))
  have hReference : Nref x = low - gRef c - (gR - gRef) c - (L₀ - Nref) x := by
    rw [hLow,sub_apply,sub_apply]
    abel
  have read_sub (v u : X 0) : read (v-u) = read v - read u := by
    have h : (v-u).val.ofLp 0 = v.val.ofLp 0 - u.val.ofLp 0 := rfl
    change G₀ ((v-u).val.ofLp 0) = G₀ (v.val.ofLp 0) - G₀ (u.val.ofLp 0)
    rw [h,map_sub]
  have hRead : read (Nref x) = read low - read (gRef c) - read ((gR-gRef) c) - read ((L₀-Nref) x) := by
    exact (congrArg read hReference).trans (by simp only [read_sub])
  refine ⟨hReference,hRead,?_⟩
  let a := read low
  let b := read (gRef c)
  let e := read ((gR-gRef) c)
  let d := read ((L₀-Nref) x)
  have hOff : IsOpen Off := C.offAxis_open
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  let flat := vol.restrict W
  let density : V → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  have hLocal : mZ = (flat.comap inc).withDensity (fun z => density (inc z)) := by
    dsimp only [mZ,flat,density,inc]
    rw [restrict_withDensity (hW.measurableSet.preimage hInc.measurable),hInc.comap_restrict]
  have hMap : Measure.map inc mZ = phys.restrict Off := by
    have hBase : Measure.map inc (flat.comap inc) = flat.restrict Off :=
      map_comap_subtype_coe hOff.measurableSet flat
    change Measure.map inc mZ = (flat.withDensity density).restrict Off
    rw [restrict_withDensity hOff.measurableSet]
    apply Measure.ext
    intro A hA
    rw [hInc.map_apply mZ A,hLocal,withDensity_apply _ (hInc.measurable hA),
      withDensity_apply _ hA,← hInc.lintegral_map density,
      ← Measure.restrict_map hInc.measurable hA,hBase]
  have hQ : Measure.QuasiMeasurePreserving inc mZ phys := by
    exact ⟨hInc.measurable,hMap ▸ (Measure.restrict_le_self : phys.restrict Off ≤ phys).absolutelyContinuous⟩
  filter_upwards [hQ.ae_eq_comp (Lp.coeFn_sub a b),hQ.ae_eq_comp (Lp.coeFn_sub (a-b) e),
    hQ.ae_eq_comp (Lp.coeFn_sub (a-b-e) d)] with z h₁ h₂ h₃
  change (a-b) z.val = a z.val - b z.val at h₁
  change (a-b-e) z.val = (a-b) z.val - e z.val at h₂
  change (a-b-e-d) z.val = (a-b-e) z.val - d z.val at h₃
  rw [hRead]
  change lith ((a-b-e-d) z.val) = lith (a z.val) - lith (b z.val) - lith (e z.val) - lith (d z.val)
  rw [h₃,h₂,h₁,map_sub,map_sub,map_sub]

end KnotHolonomy.ProofExecution20261113.OriginalASDSameLowScalarInverseGivesItsExactTransportedReferenceForcing
