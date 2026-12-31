import KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows
import KnotHolonomy.ProofExecution20261113.OriginalEveryActualPhysicalBracketColumnIsCompact
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondRowCutsOutTheSameWeakSolutions
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedArrowSuppliesThePhysicalTargetGraphCorrections
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000000


open WithLp
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Pointwise ENNReal NNReal InnerProductSpace Bundle Classical
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)

open OriginalASDRegularSourcePRO002RealizationDifferentialRows

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open OriginalTheActualSecondRowCutsOutTheSameWeakSolutions
open OriginalEveryActualPhysicalBracketColumnIsCompact
open OriginalOneFixedArrowSuppliesThePhysicalTargetGraphCorrections
open private actual_projection from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection

open OriginalOneSignedTestRecoversTheIndexAndScalarRows
open private scalar_projection from KnotHolonomy.ProofExecution20261113.OriginalOneSignedTestRecoversTheIndexAndScalarRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSurgeryDeterminesTheRemainingRows

universe u

private theorem noncentral_stabilizer {U : Type u}
    (fixes pos neg : U → Prop) :
    (¬ ∀ g, fixes g → pos g ∨ neg g) ↔ ∃ g, fixes g ∧ ¬pos g ∧ ¬neg g := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro g hg
    by_contra hc
    exact hn ⟨g,hg,fun e => hc (.inl e),fun e => hc (.inr e)⟩
  · rintro ⟨g,h,h₁,h₂⟩ hf
    exact (hf g h).elim h₁ h₂

/-- Return from reducibility of a high raw zero. The representative of the
    diagonal selected before the weight and the inclusion at zero need not
    coincide definitionally. -/
private theorem every_noncentral_old_label_is_the_origin.{v} :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions →
  S.OriginalDomainGaugeAdmissionOutput →
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  let central := ASDWeightedGauge.IsCentral S.bundle S.endGeometry S.atlas
    S.metricData.metric S.measure S.order S.reference S.nativeEnd;

  ∀ {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (incl : X → S.Configuration), Function.Injective incl →
    Equivalence S.Equivalent →
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → X →L[ℝ] X),
      (∀ w : ℂ, ‖w‖ = 1 → (central (δ w) ↔ w = 1 ∨ w = -1) ∧
        ∀ z, inter (δ w) (incl z) (incl (ρ w z))) →
    ∀ (Z : Set X), 0 ∈ Z →
      (∀ x ∈ Z, ∃ s : S.Solution, s.val = incl x) →
    ∀ a : S.Solution, (∀ (x : X) (s : S.Solution), s.val = incl x →
      S.Reducible s.val → S.Equivalent a.val s.val) →
    let arr := fun u x y => inter u (incl x) (incl y)
    let free := fun x : X => ∀ u, arr u x x → central u
    (∀ u x y z, arr u x y → arr u x z → y = z) ∧
    (∀ x, ¬free x ↔ S.Reducible (incl x)) ∧
    ∀ x ∈ Z, ¬free x → S.Equivalent (incl 0) (incl x) := by
  intro K disk ν omega S hG hDom inter central X _ _ incl hi heq δ ρ hρ Z hz hSol a hred arr free
  let gauge := fun u : S.Gauge => u.val.1
  have hr (x : X) : ¬free x ↔ S.Reducible (incl x) :=
    noncentral_stabilizer (fun u : S.Gauge => arr u x x)
      (fun u => gauge u = ASDWeightedGauge.ContinuousGauge.identity S.bundle)
      (fun u => gauge u = ASDWeightedGauge.ContinuousGauge.minusIdentity S.bundle)
  have hf0 : ¬ free 0 := by
    intro hf
    obtain ⟨h₁,h₂⟩ := hρ Complex.I Complex.norm_I
    have h : arr (δ Complex.I) 0 0 := by
      have h := h₂ 0
      rwa [map_zero] at h
    rcases h₁.mp (hf _ h) with he | he
    · have e := congrArg Complex.re he
      norm_num at e
    · have e := congrArg Complex.re he
      norm_num at e
  have hbase (x : X) (hx : x ∈ Z) (h : ¬free x) : S.Equivalent a.val (incl x) := by
    refine Exists.elim (hSol x hx) ?_
    intro s hs
    have hrx := (hr x).mp h
    exact (congrArg (S.Equivalent a.val) hs).mp
      (hred x s hs ((congrArg S.Reducible hs).mpr hrx))
  refine ⟨?_,hr,fun x hx h => heq.trans (heq.symm (hbase 0 hz hf0)) (hbase x hx h)⟩
  intro u x y z h1 h2
  exact hi ((hDom.gauge_action hG.order_admissible u (incl x)).unique h1 h2)

private theorem projected_zero_iff.{v,w}
    {X : Type u} {Y : Type v} {V : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y) (p : Y →L[ℝ] q.ker)
    (hp : ∀ y, (p y).val = y - σ (q y)) (hB : ∀ x z, q (B x z) = 0)
    (x : X) :
    (T - σ.comp (q.comp T)) x + (1/2:ℝ) • B x x = 0 ↔
      (p (T x + (1/2:ℝ) • B x x)).val = 0 := by
  rw [hp, map_add, map_smul, hB, smul_zero, add_zero]
  change T x - σ (q (T x)) + (1/2:ℝ) • B x x = 0 ↔ _
  rw [sub_add_eq_add_sub]

/-- Only the two coordinate spaces, the three operators and their witnesses
enter the algebra. The last test may read any designated slot. -/
private theorem assemble_rows.{v,w}
    {X : Type u} {C : Type v} {D : Type w}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (V : Submodule ℝ C) (Y : Submodule ℝ (WithLp 2 (C × D))) [CompleteSpace Y]
    (T₁ Tcorr : X →L[ℝ] Y) (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ)
    (L Daug : WithLp 2 (X × ℝ) →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (Ad : (X → X) → Prop) (test : Y → Prop)
    (hB : ∀ x z, q (B x z) = 0)
    (hc : IsCompactOperator (L : WithLp 2 (X × ℝ) → Y))
    (hlast : ∀ v, Λ (q ((Daug + L) v)) = 0 → (ofLp v).2 = 0)
    (hl : ∀ v, q (L v) = 0)
    (hcorr : ∀ x, Tcorr x = T₁ x + L (toLp 2 (x, (0 : ℝ))))
    (hrange : Tcorr.range = (Λ.comp q).ker)
    (hdim : Module.finrank ℝ Tcorr.ker = 2)
    (hinv : ∀ F, Ad F → ∃ G, Ad G ∧ G ∘ F = id ∧ F ∘ G = id)
    (hcompact : ∀ p, IsCompactOperator (B p : X → Y))
    (hsection : ∃ σ : V →L[ℝ] Y,
      (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) ∧
      (∀ v, q (σ v) = v) ∧
      ∀ p : Y →L[ℝ] q.ker, (∀ z, (p z).val = z - σ (q z)) →
        (∀ z, (p z).val.val = WithLp.toLp 2 (0,(ofLp z.val).2)) ∧
        (∀ z, p z = 0 ↔ test z))
    (haction : ∀ σ : V →L[ℝ] Y, (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) →
      let f := fun x => (T₁ - σ.comp (q.comp T₁)) x + (1/2:ℝ) • B x x
      ∃ Bact : (X → X) → Y →ₗ[ℝ] Y,
        Bact id = LinearMap.id ∧
        (∀ F G, Ad F → Ad G → Bact (F ∘ G) = (Bact F).comp (Bact G)) ∧
        (∀ F H, Ad F → Ad H → H ∘ F = id → Function.Injective (Bact F)) ∧
        (∀ F, Ad F → ∀ x, Bact F (f x) = f (F x)) ∧
        (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
          ∀ p z, Bact F (B p z) = B (U p) (U z)) ∧
        ∀ (U : Set X) (g : X → Y),
          (∀ F, Ad F → ∀ x ∈ U, F x ∈ U → Bact F (g x) = g (F x)) →
          ∃ G : X → Y,
            (∀ F, Ad F → ∀ x ∈ U, G (F x) = Bact F (g x)) ∧
            (∀ x, (¬∃ F, Ad F ∧ ∃ z ∈ U, F z = x) → G x = 0) ∧
            (∀ F, Ad F → ∀ x, G (F x) = Bact F (G x)) ∧ (∀ x ∈ U, G x = g x)) :
    T₁.IsFredholm ∧ T₁.index = 1 ∧
    (∀ p, IsCompactOperator (B p : X → Y)) ∧
    (∀ x, q (Tcorr x) = q (T₁ x)) ∧
    (∀ v, Λ v = 0 ↔ ∃ x, q (T₁ x) = v) ∧
    ∃ (y : Y) (σ : V →L[ℝ] Y) (π₁ : Y →L[ℝ] q.ker),
      0 < Λ (q y) ∧
      (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) ∧
      (∀ v, q (σ v) = v) ∧
      (∀ z, (π₁ z).val = z - σ (q z)) ∧
      (∀ z, π₁ z = 0 ↔ test z) ∧
      (∀ (σ' : V →L[ℝ] Y), (∀ v, (σ' v).val = WithLp.toLp 2 (v.val,0)) → σ' = σ) ∧
      (∀ π' : Y →L[ℝ] q.ker, (∀ z, (π' z).val = z - σ (q z)) → π' = π₁) ∧
      let f := fun x => (T₁ - σ.comp (q.comp T₁)) x + (1/2:ℝ) • B x x
      (∀ x, f x = 0 ↔ (WithLp.ofLp (T₁ x + (1/2:ℝ) • B x x).val).2 = 0) ∧
      ∃ Bact : (X → X) → Y →ₗ[ℝ] Y,
        Bact id = LinearMap.id ∧
        (∀ F G, Ad F → Ad G → Bact (F ∘ G) = (Bact F).comp (Bact G)) ∧
        (∀ F, Ad F → Function.Injective (Bact F)) ∧
        (∀ F, Ad F → ∀ x, Bact F (f x) = f (F x)) ∧
        (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
          ∀ p z, Bact F (B p z) = B (U p) (U z)) := by
  obtain ⟨σ,hσ,hqσ,hproj⟩ := hsection
  obtain ⟨π₁,hπ,_,hπu⟩ := scalar_projection q σ hqσ
  obtain ⟨y,hy,hqc,hker,_,_,hfred,hi⟩ :=
    recover_from_actual_surgery T₁ Tcorr q Λ σ L Daug hqσ hc hlast hl hcorr hrange hdim
  have hs := hproj π₁ hπ
  refine ⟨hfred,hi,hcompact,hqc,hker,y,σ,π₁,hy,hσ,hqσ,hπ,hs.2,?_,hπu,?_,?_⟩
  · intro σ' h
    exact ContinuousLinearMap.ext (fun v => Subtype.ext ((h v).trans (hσ v).symm))
  · intro x
    refine (projected_zero_iff T₁ B q σ π₁ hπ hB x).trans ?_
    have hp := hs.1 (T₁ x + (1/2:ℝ) • B x x)
    constructor
    · intro hz
      have e := hp.symm.trans (congrArg (fun t : Y => t.val) hz)
      exact congrArg (fun t : WithLp 2 (C × D) => (ofLp t).2) e
    · intro hz
      exact Subtype.ext (hp.trans (congrArg
        (fun w : D => (WithLp.toLp 2 (0,w) : WithLp 2 (C × D))) hz))
  refine Exists.elim (haction σ hσ) ?_
  intro A₁ hA
  refine ⟨A₁,hA.1,hA.2.1,?_,hA.2.2.2.1,hA.2.2.2.2.1⟩
  intro F hF
  refine Exists.elim (hinv F hF) ?_
  intro F' hF'
  exact hA.2.2.1 F F' hF hF'.1 hF'.2.1

/-- The same T,B,Aall,q,Λ,L,Tcorr as the selected high zero quotient. -/
theorem the_original_surgery_data_already_determine_the_other_rows :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let T := ASDAdjoint.CovariantTensor E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)

    S.GeometryConditions → ActualFlatNormalConvention S → Measured S →
    S.UnperturbedPDEAdmissionOutput → S.EndWeightConditions (fun _ => True) →
    ∀ (_q₀ : P) (a : S.Solution) (β : T 1), phys a.val β →
    let X := originalNativeSobolevSubmodule S 1 m
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    let enc := fun x : X =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
        exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl → phys (incl 0) β →
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    let Y₁ := ASDLinearization.TargetSpace μ 1
    ∀ (Q₁ : Submodule ℝ Y₁), (Q₁ : Set Y₁) = ASDLinearization.TargetSet E J S.atlas g μ A D 1 →
    ∀ (IY : H ≃L[ℝ] Q₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : H, (fun p : P => (WithLp.toLp 2
        ((WithLp.ofLp (IY f : Y₁)).1 0 p,(WithLp.ofLp (IY f : Y₁)).2 0 p) : NativePointRows)) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (Aall : Y →L[ℝ] H)
      (B : X →L[ℝ] X →L[ℝ] Y), Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →

    (∀ x z, B x z = B z x) →
    ∀ (T₁ Tcorr : X →L[ℝ] Y) (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ)
      (L Daug : WithLp 2 (X × ℝ) →L[ℝ] Y),
    ASDLinearization.Realizes E J S.atlas g μ A D m φ β X Y T₁ →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ p z, q (B p z) = 0) →
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ v, Λ (q ((Daug + L) v)) = 0 → (ofLp v).2 = 0) →
    (∀ v, q (L v) = 0) →
    (∀ x, Tcorr x = T₁ x + L (toLp 2 (x, (0 : ℝ)))) →
    Tcorr.range = (Λ.comp q).ker →
    Module.finrank ℝ Tcorr.ker = 2 →
    let Ad := fun F : X → X => ∃ u, ∀ x, weakArrow S u (incl x) (incl (F x))
    Ad id →
    (∀ F G, Ad F → Ad G → Ad (F ∘ G)) →
    (∀ F, Ad F → ∃ G, Ad G ∧ G ∘ F = id ∧ F ∘ G = id) →
    T₁.IsFredholm ∧ T₁.index = 1 ∧
    (∀ p, IsCompactOperator (B p : X → Y)) ∧
    (∀ x, q (Tcorr x) = q (T₁ x)) ∧
    (∀ v, Λ v = 0 ↔ ∃ x, q (T₁ x) = v) ∧
    ∃ (y : Y) (σ : V →L[ℝ] Y) (π₁ : Y →L[ℝ] q.ker),
      0 < Λ (q y) ∧
      (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) ∧
      (∀ v, q (σ v) = v) ∧
      (∀ z, (π₁ z).val = z - σ (q z)) ∧
      (∀ z, π₁ z = 0 ↔ (WithLp.ofLp z.val).2 0 = 0) ∧
      (∀ (σ' : V →L[ℝ] Y), (∀ v, (σ' v).val = WithLp.toLp 2 (v.val,0)) → σ' = σ) ∧
      (∀ π' : Y →L[ℝ] q.ker, (∀ z, (π' z).val = z - σ (q z)) → π' = π₁) ∧
      let f := fun x => (T₁ - σ.comp (q.comp T₁)) x + (1/2:ℝ) • B x x
      (∀ x, f x = 0 ↔ (WithLp.ofLp (T₁ x + (1/2:ℝ) • B x x).val).2 = 0) ∧
      ∃ Bact : (X → X) → Y →ₗ[ℝ] Y,
        Bact id = LinearMap.id ∧
        (∀ F G, Ad F → Ad G → Bact (F ∘ G) = (Bact F).comp (Bact G)) ∧
        (∀ F, Ad F → Function.Injective (Bact F)) ∧
        (∀ F, Ad F → ∀ x, Bact F (f x) = f (F x)) ∧
        (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
          ∀ p z, Bact F (B p z) = B (U p) (U z)) := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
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

  intro T phys hG hn hM hpde hw q₀ a β hβ X V enc PhysOne incl hcont hinj hzero hread
    H Y₁ Q₁ hQ₁ IY targetFrame hframe Y Aall B hinjA hrow hpair hsym
    T₁ Tcorr q Λ L Daug hT hq hB hc hlast hl hcorr hrange hdim Ad hid hmul hinv
  let _ : CompleteSpace X := hT.2.2.1.isComplete.completeSpace_coe
  let _ : CompleteSpace Y := hT.2.2.2.1.isComplete.completeSpace_coe
  have hpos : ∀ p : P, 0 < φ p := fun p => (hw.1.2.1 p).1
  refine assemble_rows (X := ↥X) (C := ASDDomains.JetSpace μ 0 (m-1))
    (D := ASDDomains.JetSpace μ 2 (m-1)) V Y T₁ Tcorr q Λ L Daug B Ad
    (fun z : Y => (WithLp.ofLp z.val).2 0 = 0)
    hB hc hlast hl hcorr hrange hdim hinv ?_ ?_ ?_
  · have hcompact := every_actual_physical_bracket_column_is_compact
      S (fun _ => True) hw (fun p => (hM.1 p).1) (fun p => (hM.1 p).2.2.2)
      hG q₀ Q₁ hQ₁ IY targetFrame hframe Y hT.2.1 β incl hcont hinj hzero hread hpos
      Aall B hinjA hrow hpair
    exact fun p => (hcompact p).1
  · have hsection := actual_projection S hG Y hT.2.1 Aall targetFrame hinjA hrow q hq
    refine Exists.elim hsection ?_
    intro σ hs
    refine ⟨σ,hs.1,hs.2.1,?_⟩
    intro p hp
    have hslots := hs.2.2 p hp
    exact ⟨hslots.1,hslots.2.1⟩
  intro σ hσ
  have hadm : S.OriginalAdmissionOutput :=
    ⟨(the_same_original_gauge_graph_separates_every_restricted_quotient S hG hM).1,hpde⟩
  have hweak :=
    the_same_high_weighted_quadratic_second_component_cuts_out_exactly_the_original_weak_solutions
      S hG hn hM.1 hadm (fun _ => True) hw a β hβ X hT.1 incl hread
      Y targetFrame Aall B hrow hpair T₁ hT hcont
  refine Exists.elim hweak ?_
  intro Φ hweakRows
  have hΦ := hweakRows.2.2.1
  have hraw := hweakRows.2.2.2.2.2
  exact
    the_fixed_physical_arrow_carries_the_quadratic_term_and_every_correction
      S hG hpos Φ hΦ X incl Y targetFrame Aall hinjA hrow T₁ B q σ hq hσ
      (fun x => hB x x) (fun x => (hraw x).1) hsym hid hmul hinv

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let T := ASDAdjoint.CovariantTensor E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)

    S.GeometryConditions → ActualFlatNormalConvention S → Measured S →
    S.UnperturbedPDEAdmissionOutput → S.EndWeightConditions (fun _ => True) →
    ∀ (_q₀ : P) (a : S.Solution) (β : T 1), phys a.val β →
    let X := originalNativeSobolevSubmodule S 1 m
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    let enc := fun x : X =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 m]
        exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 m)
    let PhysOne := fun (x : X) (v : T 1) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 m (fun _ => 1) (enc x) v
    ∀ incl : X → S.Configuration, Continuous incl → Function.Injective incl → phys (incl 0) β →
    (∀ (x : X) (v : T 1), PhysOne x v → phys (incl x) (fun q => β q + φ q • v q)) →
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
    let Y₁ := ASDLinearization.TargetSpace μ 1
    ∀ (Q₁ : Submodule ℝ Y₁), (Q₁ : Set Y₁) = ASDLinearization.TargetSet E J S.atlas g μ A D 1 →
    ∀ (IY : H ≃L[ℝ] Q₁)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : H, (fun p : P => (WithLp.toLp 2
        ((WithLp.ofLp (IY f : Y₁)).1 0 p,(WithLp.ofLp (IY f : Y₁)).2 0 p) : NativePointRows)) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m)) (Aall : Y →L[ℝ] H)
      (B : X →L[ℝ] X →L[ℝ] Y), Function.Injective Aall →
      (∀ y : Y, ∀ᵐ p ∂S.measure, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    (∀ (p z : X) (U V : ASDAdjoint.CovariantTensor E 1), PhysOne p U → PhysOne z V → ∀ᵐ q ∂μ,
            let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
            let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
              op z t = op x (op y t) - op y (op x t)
            let r := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g q
                ASDDomains.coefficientBasis W.toContinuousMultilinearMap) : NativePointRows)
            let sd := fun W : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
              (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt S.completion g q W)
            ∃ F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q,
              targetFrame q ((Aall (B p z)) q) = r (sd F) ∧
              ∀ x w, ∃ u v : ASDAdjoint.Fiber E q,
                isC (U q ![x]) (V q ![w]) u ∧
                isC (U q ![w]) (V q ![x]) v ∧
                F ![x,w] = φ q • (u - v)) →

    (∀ x z, B x z = B z x) →
    ∀ (T₁ Tcorr : X →L[ℝ] Y) (q : Y →L[ℝ] V) (Λ : V →L[ℝ] ℝ)
      (L Daug : WithLp 2 (X × ℝ) →L[ℝ] Y),
    ASDLinearization.Realizes E J S.atlas g μ A D m φ β X Y T₁ →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ p z, q (B p z) = 0) →
    IsCompactOperator (L : WithLp 2 (X × ℝ) → Y) →
    (∀ v, Λ (q ((Daug + L) v)) = 0 → (ofLp v).2 = 0) →
    (∀ v, q (L v) = 0) →
    (∀ x, Tcorr x = T₁ x + L (toLp 2 (x, (0 : ℝ)))) →
    Tcorr.range = (Λ.comp q).ker →
    Module.finrank ℝ Tcorr.ker = 2 →
    let Ad := fun F : X → X => ∃ u, ∀ x, weakArrow S u (incl x) (incl (F x))
    Ad id →
    (∀ F G, Ad F → Ad G → Ad (F ∘ G)) →
    (∀ F, Ad F → ∃ G, Ad G ∧ G ∘ F = id ∧ F ∘ G = id) →
    T₁.IsFredholm ∧ T₁.index = 1 ∧
    (∀ p, IsCompactOperator (B p : X → Y)) ∧
    (∀ x, q (Tcorr x) = q (T₁ x)) ∧
    (∀ v, Λ v = 0 ↔ ∃ x, q (T₁ x) = v) ∧
    ∃ (y : Y) (σ : V →L[ℝ] Y) (π₁ : Y →L[ℝ] q.ker),
      0 < Λ (q y) ∧
      (∀ v, (σ v).val = WithLp.toLp 2 (v.val,0)) ∧
      (∀ v, q (σ v) = v) ∧
      (∀ z, (π₁ z).val = z - σ (q z)) ∧
      (∀ z, π₁ z = 0 ↔ (WithLp.ofLp z.val).2 0 = 0) ∧
      (∀ (σ' : V →L[ℝ] Y), (∀ v, (σ' v).val = WithLp.toLp 2 (v.val,0)) → σ' = σ) ∧
      (∀ π' : Y →L[ℝ] q.ker, (∀ z, (π' z).val = z - σ (q z)) → π' = π₁) ∧
      let f := fun x => (T₁ - σ.comp (q.comp T₁)) x + (1/2:ℝ) • B x x
      (∀ x, f x = 0 ↔ (WithLp.ofLp (T₁ x + (1/2:ℝ) • B x x).val).2 = 0) ∧
      ∃ Bact : (X → X) → Y →ₗ[ℝ] Y,
        Bact id = LinearMap.id ∧
        (∀ F G, Ad F → Ad G → Bact (F ∘ G) = (Bact F).comp (Bact G)) ∧
        (∀ F, Ad F → Function.Injective (Bact F)) ∧
        (∀ F, Ad F → ∀ x, Bact F (f x) = f (F x)) ∧
        (∀ F, Ad F → ∀ U : X →ₗ[ℝ] X, (∀ x z, F (x+z) = F x + U z) →
          ∀ p z, Bact F (B p z) = B (U p) (U z)) := the_original_surgery_data_already_determine_the_other_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSurgeryDeterminesTheRemainingRows
