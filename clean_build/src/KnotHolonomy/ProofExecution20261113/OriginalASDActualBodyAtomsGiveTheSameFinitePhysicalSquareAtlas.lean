import KnotHolonomy.ProofExecution20261113.OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1220:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bb43694270b8_B1220_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V4 := Model 4

private structure BodyAtom (M : Type) (Site : Type) where
  plate : Set M
  bump : M → ℝ
  wide : Set M
  site : Option Site
  small : Set V4
  seed : V4 → ℝ

set_option linter.style.haveILetI false in
private def atomPayload :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  ∀ (ε : ℝ) (W : P → Set M) (Ureg : P → Set V) (z : M)
    (a : BodyAtom M (Completion.Surface disk)), Prop := by
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad ε W Ureg z a
  let plate := a.plate
  let Φ := a.bump
  let wide := a.wide
  let site := a.site
  let smallQ := a.small
  let seed := a.seed
  exact
        ((∃ s : Completion.Surface disk,
          site = some s ∧ z = Completion.surfaceMap disk s ∧
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource G ν C.chart;
            let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
            let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
              ASDAdjoint.coverPoint ν C.chart z;
            let EndA := ad →L[ℝ] ad;
            ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
            ∃ (gc : SmoothMetric (n := 4) (Model 4))
                (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
              ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
                gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
                g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
                  (ASDAdjoint.coverTangent ν C.chart z v)) ∧
              let gram := fun x : Model 4 => (fun i j : Fin 4 =>
                gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
              let Γ := fun (i j k : Fin 4) (x : Model 4) =>
                (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
              let I := ContinuousLinearMap.id ℝ ad;
              let Bφ := fun (i : Fin 4) (x : Model 4) =>
                B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
              let lower := fun (k : Fin 4) (x : Model 4) =>
                (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                  (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
              let zero := fun x : Model 4 =>
                (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                  (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
                    ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
              ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
              (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
              (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
                CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
                (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  θ z.val = C.fiberIsometry z (T (pc z) 0)) →
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  C.fiberIsometry z (((S.weight (pc z))⁻¹) •
                      scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
                    -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                        fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
                    (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val)) ∧
              let V := Model 4;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let F := ASDGeometry.uniformizingMap G ν C.chart;
              let Mat := Matrix (Fin 4) (Fin 4) ℝ;
              let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
              let mOne : Mat := fun i j => if i = j then 1 else 0;
              let bin := fun (Gm : Mat) (u v : V) =>
                ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * Gm i j * v.ofLp j;
              let op := fun (A : V → Mat) (b : Fin 4 → V → EndA) (c : V → EndA)
                  (f : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j • fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
                  (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
              x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ F x₀ = Completion.surfaceMap disk s ∧
                ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
                  let same := fun (h : Gamma) (j : ℤ) =>
                    (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                    (∀ v : ad, h.val.2 v = C.isotropy j v);
                  (∀ h : Gamma, ∃ j : ℤ, same h j) ∧ (∀ j : ℤ, ∃ h : Gamma, same h j) ∧
                  (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : Gamma),
                    h.val.1 z.val = z.val → h = 1) ∧
                  ∃ L : V ≃L[ℝ] V,
                    let coord := fun x : V => x₀ + L x;
                    let back := fun x : V => L.symm (x - x₀);
                    let Uhat := coord ⁻¹' U;
                    let Ghat := fun x => (fun i j => bin (gram (coord x)) (L (dir i)) (L (dir j)) : Mat);
                    let bhat := fun i x => ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord x);
                    let chat := zero ∘ coord;
                    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
                    IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
                    ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
                    (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
                    0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
                    (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
                      op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) ∧
                    ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
                      closure Vsmall ⊆ Uhat ∩ box ∧
                      (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
                      ∃ r R : ℝ, 0 < r ∧ r < R ∧
                        let Q := Metric.closedBall x₀ R;
                        let μQ := (volume : Measure V).restrict Q;
                        IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
                        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
                          MeasurePreserving (h.val.1.symm : V → V) μQ μQ) ∧
                        ∃ (χ₀ η : V → ℝ),
                          let Aχ₀ := F '' tsupport χ₀;
                          plate = F '' (U ∩ interior {z : V | χ₀ z = 1}) ∧
                          wide = Aχ₀ ∧ smallQ = tsupport χ₀ ∧ seed = (fun x => (χ₀ x)^2) ∧
                          ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ η ∧
                          (∀ z : V, χ₀ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                          (∀ z ∈ Metric.ball x₀ r, χ₀ z = 1) ∧
                          tsupport χ₀ ⊆ interior {z : V | η z = 1} ∧
                          tsupport η ⊆ interior Q ∧ tsupport χ₀ ⊆ interior Q ∧
                          (∀ (k : ℤ) (z : V), χ₀ (ASDAdjoint.deckCoordinates ν k z) = χ₀ z ∧
                            η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
                          IsCompact Aχ₀ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
                          Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ₀ ∧
                          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
                          (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ₀ z)^2) ∧
                          ∀ t : Completion.Surface disk,
                            let Ct := S.atlas.charts t;
                            let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                            let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                            let f := Φ ∘ Ft;
                            ContDiffOn ℝ ∞ f Ut ∧
                            ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut

          ) ∨ (∃ p : P, site = none ∧ z = p.val ∧
            let c := extChartAt (𝓡 4) p;
            let toAmbient := (Subtype.val : P → M) ∘ c.symm;
            ∃ (Q : Set V) (χ₁ η : V → ℝ) (Ψ : M → ℝ),
              let Aχ₁ := toAmbient '' tsupport χ₁;
              let Aη := toAmbient '' tsupport η;
              IsCompact Q ∧ Q ⊆ c.target ∩ Ureg p ∧ toAmbient '' Q ⊆ W p ∧
              ContDiff ℝ ∞ χ₁ ∧ ContDiff ℝ ∞ η ∧
              (∀ z : V, χ₁ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
              tsupport χ₁ ⊆ interior {z : V | η z = 1} ∧ tsupport η ⊆ interior Q ∧ tsupport χ₁ ⊆ interior Q ∧
              IsCompact Aχ₁ ∧ IsCompact Aη ∧
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Ψ ∧
              (∀ x : M, Φ x ∈ Icc (0 : ℝ) 1 ∧ Ψ x ∈ Icc (0 : ℝ) 1) ∧
              tsupport Φ ⊆ Aχ₁ ∧ tsupport Ψ ⊆ Aη ∧
              (∀ q : P, q ∈ c.source → Φ q.val = χ₁ (c q) ∧ Ψ q.val = η (c q)) ∧
              wide = Aχ₁ ∧ smallQ = tsupport χ₁ ∧ seed = χ₁ ∧
              IsOpen plate ∧ p.val ∈ plate ∧ plate ⊆ Aχ₁ ∧ (∀ x ∈ plate, Φ x = 1) ∧
              ∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let Us := ASDGeometry.uniformizingSource G ν C.chart;
                let F := ASDGeometry.uniformizingMap G ν C.chart;
                let lift := fun u : M → ℝ => u ∘ F;
                ContDiffOn ℝ ∞ (lift Φ) Us ∧ ContDiffOn ℝ ∞ (lift Ψ) Us ∧
                (∀ k : ℤ, Set.EqOn ((lift Φ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Φ) Us ∧
                  Set.EqOn ((lift Ψ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Ψ) Us) ∧
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  lift Φ z.val = Φ (ASDAdjoint.coverPoint ν C.chart z).val ∧
                  lift Ψ z.val = Ψ (ASDAdjoint.coverPoint ν C.chart z).val
          ))

private theorem square_support (f : V4 → ℝ) :
    tsupport (fun x => (f x)^2) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra h
  have hz : f x = 0 := image_eq_zero_of_notMem_tsupport h
  exact hx (by simp [hz])

run_cmd recordBoundary "LITERAL_AXIS_AND_REGULAR_ATOM_PAYLOADS"

set_option linter.style.haveILetI false in
private def literalOriginalJudgment : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ t : Completion.Surface disk,
    let Ct := S.atlas.charts t;
    let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
    ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w Ut ∧ (∀ x ∈ Ut, 0 < w x) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν Ct.chart,
        w z.val = S.weight (ASDAdjoint.coverPoint ν Ct.chart z)) →
  ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
  ∀ (W : P → Set M) (Ureg : P → Set V),
    (∀ p : P, IsOpen (W p) ∧ p.val ∈ W p ∧ IsOpen (Ureg p) ∧
      extChartAt (𝓡 4) p p ∈ Ureg p) →
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
      bodyWeight (em e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (em false) ∪ Set.range (em true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let time := height ∘ F;
      let bodyLift := bodyWeight ∘ F;
      let endLift := fun e => endWeight e ∘ F;
      ContDiffOn ℝ ∞ bodyLift U ∧ (∀ e, ContDiffOn ℝ ∞ (endLift e) U) ∧
      (∀ k : ℤ, Set.EqOn (bodyLift ∘ ASDAdjoint.deckCoordinates ν k) bodyLift U ∧
        ∀ e, Set.EqOn ((endLift e) ∘ ASDAdjoint.deckCoordinates ν k) (endLift e) U) ∧
      (∀ z ∈ U, F z ∉ tsupport bodyWeight → bodyLift z = 0) ∧
      ∀ e : Bool,
        let O := U ∩ F ⁻¹' (em e '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
        ∃ gc : SmoothMetric (n := 4) V,
          let m := fun (x u v : V) =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v);
          let H := fun (a : V → ℝ) (x u v : V) =>
            (fderiv ℝ (fderiv ℝ a) x) u v -
              fderiv ℝ a x (originalCoverChristoffelLinear gc x u v);
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : V,
            m z.val u v = S.metricData.metric.tensor (ASDAdjoint.coverPoint ν C.chart z)
              (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) ∧
          IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
          Set.EqOn (endLift e) (χ ∘ time) O ∧ Set.EqOn bodyLift (ζ ∘ time) O ∧
          ∀ x ∈ O, ∀ u v : V,
            (fderiv ℝ time x v)^2 ≤ m x v v ∧
            fderiv ℝ (endLift e) x v = deriv χ (time x) * fderiv ℝ time x v ∧
            fderiv ℝ bodyLift x v = deriv ζ (time x) * fderiv ℝ time x v ∧
            H (endLift e) x u v =
              deriv (deriv χ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v ∧
            H bodyLift x u v =
              deriv (deriv ζ) (time x) * fderiv ℝ time x u * fderiv ℝ time x v) ∧

    let A := tsupport bodyWeight;
    let liftOn := fun (f : P → ℝ) (s : Completion.Surface disk) (v : V → ℝ) =>
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ContDiffOn ℝ ∞ v U ∧
      (∀ (k : ℤ) (x : V), x ∈ U → v (ASDAdjoint.deckCoordinates ν k x) = v x) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        v z.val = f (ASDAdjoint.coverPoint ν C.chart z);
    ∃ (n : ℕ) (center : Fin n → M) (plates : Fin n → Set M)
      (bumps : Fin n → M → ℝ) (wides : Fin n → Set M)
      (sites : Fin n → Option (Completion.Surface disk))
      (smallQs : Fin n → Set V) (seeds : Fin n → V → ℝ),
      A ⊆ (⋃ i : Fin n, plates i) ∧
      (∀ i,
        let z := center i;
        let plate := plates i;
        let Φ := bumps i;
        let wide := wides i;
        let smallQ := smallQs i;
        let seed := seeds i;
        z ∈ A ∧ z ∈ plate ∧
        ((∃ s : Completion.Surface disk,
          sites i = some s ∧ z = Completion.surfaceMap disk s ∧
            let C := S.atlas.charts s;
            let U := ASDGeometry.uniformizingSource G ν C.chart;
            let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
            let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
              ASDAdjoint.coverPoint ν C.chart z;
            let EndA := ad →L[ℝ] ad;
            ∃ w : Model 4 → ℝ, ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) ∧
            ∃ (gc : SmoothMetric (n := 4) (Model 4))
                (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
              ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
              (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
                gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
                g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
                  (ASDAdjoint.coverTangent ν C.chart z v)) ∧
              let gram := fun x : Model 4 => (fun i j : Fin 4 =>
                gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
                  ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
              let Γ := fun (i j k : Fin 4) (x : Model 4) =>
                (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
              let I := ContinuousLinearMap.id ℝ ad;
              let Bφ := fun (i : Fin 4) (x : Model 4) =>
                B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
              let lower := fun (k : Fin 4) (x : Model 4) =>
                (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                  (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
              let zero := fun x : Model 4 =>
                (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                  (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
                    ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
              ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
              (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
              (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
                CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
                (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  θ z.val = C.fiberIsometry z (T (pc z) 0)) →
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  C.fiberIsometry z (((S.weight (pc z))⁻¹) •
                      scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
                    -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                        fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
                    (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val)) ∧
              let V := Model 4;
              let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
              let F := ASDGeometry.uniformizingMap G ν C.chart;
              let Mat := Matrix (Fin 4) (Fin 4) ℝ;
              let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
              let mOne : Mat := fun i j => if i = j then 1 else 0;
              let bin := fun (Gm : Mat) (u v : V) =>
                ∑ i : Fin 4, ∑ j : Fin 4, u.ofLp i * Gm i j * v.ofLp j;
              let op := fun (A : V → Mat) (b : Fin 4 → V → EndA) (c : V → EndA)
                  (f : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4, mi (A x) i j • fderiv ℝ (fun z => fderiv ℝ f z (dir j)) x (dir i)) +
                  (∑ i : Fin 4, b i x (fderiv ℝ f x (dir i))) + c x (f x);
              x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ F x₀ = Completion.surfaceMap disk s ∧
                ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
                  let same := fun (h : Gamma) (j : ℤ) =>
                    (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                    (∀ v : ad, h.val.2 v = C.isotropy j v);
                  (∀ h : Gamma, ∃ j : ℤ, same h j) ∧ (∀ j : ℤ, ∃ h : Gamma, same h j) ∧
                  (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (h : Gamma),
                    h.val.1 z.val = z.val → h = 1) ∧
                  ∃ L : V ≃L[ℝ] V,
                    let coord := fun x : V => x₀ + L x;
                    let back := fun x : V => L.symm (x - x₀);
                    let Uhat := coord ⁻¹' U;
                    let Ghat := fun x => (fun i j => bin (gram (coord x)) (L (dir i)) (L (dir j)) : Mat);
                    let bhat := fun i x => ∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j (coord x);
                    let chat := zero ∘ coord;
                    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
                    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
                    IsOpen Uhat ∧ 0 ∈ Uhat ∧ Ghat 0 = mOne ∧
                    ContDiffOn ℝ ∞ Ghat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (Ghat x)) ∧
                    (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
                    0 < jac ∧ Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume ∧
                    (∀ f : V → ad, ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
                      op Ghat bhat chat (f ∘ coord) x = op gram lower zero f (coord x)) ∧
                    ∃ Vsmall : Set V, IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
                      closure Vsmall ⊆ Uhat ∩ box ∧
                      (∀ i j z, z ∈ Vsmall → |mOne i j - mi (Ghat z) i j| ≤ ε) ∧
                      ∃ r R : ℝ, 0 < r ∧ r < R ∧
                        let Q := Metric.closedBall x₀ R;
                        let μQ := (volume : Measure V).restrict Q;
                        IsCompact Q ∧ Q ⊆ U ∧ back '' Q ⊆ Vsmall ∧
                        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧
                          MeasurePreserving (h.val.1.symm : V → V) μQ μQ) ∧
                        ∃ (χ₀ η : V → ℝ),
                          let Aχ₀ := F '' tsupport χ₀;
                          plate = F '' (U ∩ interior {z : V | χ₀ z = 1}) ∧
                          wide = Aχ₀ ∧ smallQ = tsupport χ₀ ∧ seed = (fun x => (χ₀ x)^2) ∧
                          ContDiff ℝ ∞ χ₀ ∧ ContDiff ℝ ∞ η ∧
                          (∀ z : V, χ₀ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
                          (∀ z ∈ Metric.ball x₀ r, χ₀ z = 1) ∧
                          tsupport χ₀ ⊆ interior {z : V | η z = 1} ∧
                          tsupport η ⊆ interior Q ∧ tsupport χ₀ ⊆ interior Q ∧
                          (∀ (k : ℤ) (z : V), χ₀ (ASDAdjoint.deckCoordinates ν k z) = χ₀ z ∧
                            η (ASDAdjoint.deckCoordinates ν k z) = η z) ∧
                          IsCompact Aχ₀ ∧ IsOpen plate ∧ Completion.surfaceMap disk s ∈ plate ∧
                          Continuous Φ ∧ (∀ p : M, 0 ≤ Φ p) ∧ tsupport Φ ⊆ Aχ₀ ∧
                          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => Φ p.val) ∧
                          (∀ p ∈ plate, Φ p = 1) ∧ (∀ z ∈ U, Φ (F z) = (χ₀ z)^2) ∧
                          ∀ t : Completion.Surface disk,
                            let Ct := S.atlas.charts t;
                            let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
                            let Ft := ASDGeometry.uniformizingMap G ν Ct.chart;
                            let f := Φ ∘ Ft;
                            ContDiffOn ℝ ∞ f Ut ∧
                            ∀ k : ℤ, Set.EqOn (f ∘ ASDAdjoint.deckCoordinates ν k) f Ut

          ) ∨ (∃ p : P, sites i = none ∧ z = p.val ∧
            let c := extChartAt (𝓡 4) p;
            let toAmbient := (Subtype.val : P → M) ∘ c.symm;
            ∃ (Q : Set V) (χ₁ η : V → ℝ) (Ψ : M → ℝ),
              let Aχ₁ := toAmbient '' tsupport χ₁;
              let Aη := toAmbient '' tsupport η;
              IsCompact Q ∧ Q ⊆ c.target ∩ Ureg p ∧ toAmbient '' Q ⊆ W p ∧
              ContDiff ℝ ∞ χ₁ ∧ ContDiff ℝ ∞ η ∧
              (∀ z : V, χ₁ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
              tsupport χ₁ ⊆ interior {z : V | η z = 1} ∧ tsupport η ⊆ interior Q ∧ tsupport χ₁ ⊆ interior Q ∧
              IsCompact Aχ₁ ∧ IsCompact Aη ∧
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Ψ ∧
              (∀ x : M, Φ x ∈ Icc (0 : ℝ) 1 ∧ Ψ x ∈ Icc (0 : ℝ) 1) ∧
              tsupport Φ ⊆ Aχ₁ ∧ tsupport Ψ ⊆ Aη ∧
              (∀ q : P, q ∈ c.source → Φ q.val = χ₁ (c q) ∧ Ψ q.val = η (c q)) ∧
              wide = Aχ₁ ∧ smallQ = tsupport χ₁ ∧ seed = χ₁ ∧
              IsOpen plate ∧ p.val ∈ plate ∧ plate ⊆ Aχ₁ ∧ (∀ x ∈ plate, Φ x = 1) ∧
              ∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let Us := ASDGeometry.uniformizingSource G ν C.chart;
                let F := ASDGeometry.uniformizingMap G ν C.chart;
                let lift := fun u : M → ℝ => u ∘ F;
                ContDiffOn ℝ ∞ (lift Φ) Us ∧ ContDiffOn ℝ ∞ (lift Ψ) Us ∧
                (∀ k : ℤ, Set.EqOn ((lift Φ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Φ) Us ∧
                  Set.EqOn ((lift Ψ) ∘ ASDAdjoint.deckCoordinates ν k) (lift Ψ) Us) ∧
                ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
                  lift Φ z.val = Φ (ASDAdjoint.coverPoint ν C.chart z).val ∧
                  lift Ψ z.val = Ψ (ASDAdjoint.coverPoint ν C.chart z).val
          ))) ∧
      let β := fun p : P => bodyWeight p.val;
      let ψ := fun i (p : P) => bumps i p.val;
      let normSq := fun p : P => ∑ i, (ψ i p)^2;
      let χ := fun i p => β p * ψ i p / Real.sqrt (normSq p);
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
      (∀ i (p : P), p.val ∉ A ∩ wides i → χ i p = 0) ∧
      (∀ p : P, (∑ i, (χ i p)^2) + (endWeight false p.val)^2 +
        (endWeight true p.val)^2 = 1) ∧
      (∀ i s, ∃ cv : V → ℝ, liftOn (χ i) s cv) ∧
      ∀ i s, sites i = some s → ∃ ci : V → ℝ,
        liftOn (χ i) s ci ∧ ContDiff ℝ ∞ ci ∧ tsupport ci ⊆ smallQs i

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_body_residual_has_its_same_finite_regular_and_axis_cover :
    literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
  classical
  intro K disk ν omega S G P V M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hS hWeight hWeightLift ε hε hε' W Ureg hOn em height angle χ ζ
  obtain ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,hEndJets⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets S hS
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,hEndJets,?_⟩
  intro A liftOn
  let I := ULift.{u} A
  let domain (t : Completion.Surface disk) := ASDGeometry.uniformizingSource G ν (S.atlas.charts t).chart
  let F (t : Completion.Surface disk) := ASDGeometry.uniformizingMap G ν (S.atlas.charts t).chart
  let inc : P → M := Subtype.val
  have hInc : ContMDiff (𝓡 4) (𝓡 4) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)
  let β : P → ℝ := bodyWeight ∘ inc
  let ew (e : Bool) : P → ℝ := endWeight e ∘ inc
  have hβ (t : Completion.Surface disk) : ∃ b : V → ℝ,
      liftOn β t b ∧ ∀ x ∈ domain t, F t x ∉ A → b x = 0 := by
    obtain ⟨hs,_,hd,hz,_⟩ := hEndJets t
    refine ⟨bodyWeight ∘ F t,⟨hs, ?_,fun _ => rfl⟩,hz⟩
    intro k x hx
    exact (hd k).1 hx
  run_tac liftM (recordBoundary "SAME_B1217_COMPACT_BODY_AND_FULL_AXIS_END_JETS")
  let Good (x : M) (d : BodyAtom M (Completion.Surface disk)) : Prop :=
    x ∈ d.plate ∧ (IsOpen d.plate ∧ ∀ y ∈ d.plate, d.bump y = 1) ∧
    (Continuous d.bump ∧ (∀ y, 0 ≤ d.bump y) ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (d.bump ∘ inc)) ∧
    (IsCompact d.wide ∧ ∀ y, y ∉ d.wide → d.bump y = 0) ∧
    (∀ t : Completion.Surface disk, liftOn (d.bump ∘ inc) t (d.bump ∘ F t)) ∧
    (∀ t : Completion.Surface disk, d.site = some t →
      IsCompact d.small ∧ d.small ⊆ domain t ∧ d.wide ⊆ F t '' d.small ∧
      liftOn (d.bump ∘ inc) t d.seed ∧ ContDiff ℝ ∞ d.seed ∧ tsupport d.seed ⊆ d.small) ∧
    atomPayload S ε W Ureg x d
  have hAll (x : I) : ∃ d : BodyAtom M (Completion.Surface disk), Good x.down.val d := by
    let z : M := x.down.val
    by_cases ha : z ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s,hs⟩ := ha
      obtain ⟨w,hw,hwPos,hwRead,gc,B,hB,hPull,hGram,hPos,hLower,hZero,hOp,
        hxU,hxNormal,hxMap,hTail⟩ :=
        OriginalASDAxisBodyPatchesHaveTheirSameActualNormalizedAtoms.each_original_axis_point_has_a_same_metric_normalized_body_atom_and_open_plateau
          S hS hWeight hWeightLift s
      obtain ⟨Γ,fi,hTo,hFrom,hFree,L,hUhat,hZeroU,hOneGram,hGhat,hPosG,hBhat,hChat,
        hJac,hMeasure,hAffine,Vsmall,hOpenV,hVZero,hCompactV,hSubV,hSmallInv,
        r,R,hr,hrR,hQc,hQU,hBack,hDeckQ,
        χ₀,η,Φ,hχ₀,hη,hRange,hBall,hPlateauη,hSuppη,hSuppχ,hDeck,
        hCompact,hOpen,hAtCenter,hCont,hNonneg,hPhiSupp,hPhiDiff,hPlateau,hRead,hAllLift⟩ :=
          hTail ε hε hε'
      let plate := F s '' (domain s ∩ interior {y : V | χ₀ y = 1})
      let d : BodyAtom M (Completion.Surface disk) :=
        ⟨plate, Φ, F s '' tsupport χ₀, some s, tsupport χ₀, fun y => (χ₀ y)^2⟩
      have hWide : ∀ y, y ∉ d.wide → d.bump y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport (f := Φ) (fun h => hy (hPhiSupp h))
      have hzPlate : z ∈ d.plate := hs ▸ hAtCenter
      refine ⟨d,hzPlate,⟨hOpen,hPlateau⟩,⟨hCont,hNonneg,hPhiDiff⟩,
        ⟨hCompact,hWide⟩,?_,?_,?_⟩
      · intro t
        refine ⟨(hAllLift t).1, ?_, fun _ => rfl⟩
        intro k y hy
        exact (hAllLift t).2 k hy
      · intro t ht
        have he : s = t := Option.some.inj ht
        subst t
        have hq : tsupport χ₀ ⊆ Metric.closedBall
            ((S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s)) R :=
          hSuppχ.trans interior_subset
        have hsQ : IsCompact (tsupport χ₀) := hQc.of_isClosed_subset (isClosed_tsupport χ₀) hq
        refine ⟨hsQ,hq.trans hQU,Subset.rfl,?_,hχ₀.pow 2,square_support χ₀⟩
        refine ⟨(hχ₀.pow 2).contDiffOn, ?_, ?_⟩
        · intro k y _
          change (χ₀ (ASDAdjoint.deckCoordinates ν k y))^2 = (χ₀ y)^2
          rw [(hDeck k y).1]
        · intro a
          exact (hRead a.val a.property.1).symm
      · unfold atomPayload
        apply Or.inl
        refine ⟨s,rfl,hs.symm,w,hw,hwPos,hwRead,gc,B,hB,hPull,hGram,hPos,hLower,hZero,hOp,
          hxU,hxNormal,hxMap,Γ,fi,hTo,hFrom,hFree,L,?_⟩
        refine ⟨hUhat,hZeroU,hOneGram,hGhat,hPosG,hBhat,hChat,hJac,hMeasure,hAffine,
          Vsmall,hOpenV,hVZero,hCompactV,hSubV,hSmallInv,r,R,hr,hrR,hQc,hQU,hBack,hDeckQ,?_⟩
        exact ⟨χ₀,η,rfl,rfl,rfl,rfl,hχ₀,hη,hRange,hBall,hPlateauη,hSuppη,hSuppχ,hDeck,
          hCompact,hOpen,hAtCenter,hCont,hNonneg,hPhiSupp,hPhiDiff,hPlateau,hRead,hAllLift⟩
    · let p : P := ⟨z,ha⟩
      obtain ⟨hW,hpW,hReg,hpReg⟩ := hOn p
      obtain ⟨Q,χ₁,η,Φ,Ψ,plate,hQ,hQRegion,hQAmbient,hχ₁,hη,hRange,hηPlat,hSuppη,hSuppχ,
        hχCompl,hηCompl,hΦSm,hΨSm,hRangeBoth,hΦSupp,hΨSupp,hCoord,hOpen,hpPlate,
        hPlateA,hPlateau,hAllLift⟩ :=
        OriginalASDRegularBodyBumpsHaveTheirActualAmbientAndFullAxisReads.same_regular_chart_yields_nested_physical_bumps_with_every_actual_native_lift
          S p (W p) (Ureg p) hW hpW hReg hpReg
      let c := extChartAt (𝓡 4) p
      let toAmbient := (Subtype.val : P → M) ∘ c.symm
      let d : BodyAtom M (Completion.Surface disk) :=
        ⟨plate, Φ, toAmbient '' tsupport χ₁, none, tsupport χ₁, χ₁⟩
      have hWide : ∀ y, y ∉ d.wide → d.bump y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport (f := Φ) (fun h => hy (hΦSupp h))
      refine ⟨d,hpPlate,⟨hOpen,hPlateau⟩,⟨hΦSm.continuous,fun y => (hRangeBoth y).1.1,hΦSm.comp hInc⟩,
        ⟨hχCompl,hWide⟩,?_,?_,?_⟩
      · intro t
        refine ⟨(hAllLift t).1, ?_, fun _ => rfl⟩
        intro k y hy
        exact (hAllLift t).2.2.1 k |>.1 hy
      · intro t ht
        change none = some t at ht
        cases ht
      · unfold atomPayload
        apply Or.inr
        refine ⟨p,rfl,rfl,Q,χ₁,η,Ψ,hQ,hQRegion,hQAmbient,hχ₁,hη,hRange,hηPlat,hSuppη,hSuppχ,
          hχCompl,hηCompl,hΦSm,hΨSm,hRangeBoth,hΦSupp,hΨSupp,hCoord,rfl,rfl,rfl,
          hOpen,hpPlate,hPlateA,hPlateau,hAllLift⟩
  run_tac liftM (recordBoundary "SAME_ACTUAL_AXIS_AND_REGULAR_ATOMS_AT_EACH_COMPACT_CENTER")
  choose atom hAtom using hAll
  let plates (i : I) := (atom i).plate
  let bumps (i : I) := (atom i).bump
  let wides (i : I) := (atom i).wide
  let sites (i : I) := (atom i).site
  let smallQs (i : I) := (atom i).small
  let seeds (i : I) := (atom i).seed
  have hCover : A ⊆ ⋃ i : I, plates i := by
    intro x hx
    let i : I := ULift.up ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨i,(hAtom i).1⟩
  have hPlate (i : I) : IsOpen (plates i) ∧ ∀ x ∈ plates i, bumps i x = 1 := (hAtom i).2.1
  have hBump (i : I) : Continuous (bumps i) ∧ (∀ x, 0 ≤ bumps i x) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => bumps i p.val) := (hAtom i).2.2.1
  have hWides (i : I) : IsCompact (wides i) ∧ ∀ x, x ∉ wides i → bumps i x = 0 := (hAtom i).2.2.2.1
  have hLiftOn (i : I) (s : Completion.Surface disk) : ∃ f : V → ℝ,
      liftOn (fun p : P => bumps i p.val) s f ∧ EqOn f (bumps i ∘ F s) (domain s) :=
    ⟨bumps i ∘ F s,(hAtom i).2.2.2.2.1 s,fun _ _ => rfl⟩
  have hSeed (i : I) (s : Completion.Surface disk) (hs : sites i = some s) :
      IsCompact (smallQs i) ∧ smallQs i ⊆ domain s ∧ wides i ⊆ F s '' smallQs i ∧
      liftOn (fun p : P => bumps i p.val) s (seeds i) ∧
      ContDiff ℝ ∞ (seeds i) ∧ tsupport (seeds i) ⊆ smallQs i :=
    (hAtom i).2.2.2.2.2.1 s hs
  obtain ⟨n,idx,hFinite,hNorm⟩ :=
    OriginalASDLocalBodyPlateausGiveTheActualFiniteNativeSquarePartition.the_actual_compact_body_has_a_finite_native_square_partition_from_its_same_open_plateaus
      S A hBodyCompact β ew (hBodySmooth.comp hInc) (fun p => (hBodyRange p.val).1)
      (fun p hp => image_eq_zero_of_notMem_tsupport (f := bodyWeight) hp) (fun p => hSquares p.val)
      hβ I plates bumps wides hPlate hCover hBump hWides hLiftOn sites smallQs seeds hSeed
  run_tac liftM (recordBoundary "SINGLE_B1213_FINITE_SUBCOVER_AND_EXACT_SQUARE_NORMALIZATION")
  refine ⟨n,fun i => (idx i).down.val,plates ∘ idx,bumps ∘ idx,wides ∘ idx,sites ∘ idx,
    smallQs ∘ idx,seeds ∘ idx,hFinite,?_,hNorm⟩
  intro i
  exact ⟨(idx i).down.property,(hAtom (idx i)).1,(hAtom (idx i)).2.2.2.2.2.2⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
