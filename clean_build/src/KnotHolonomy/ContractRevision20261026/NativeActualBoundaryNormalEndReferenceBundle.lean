import KnotHolonomy.ContractRevision20261026.NativeActualBoundaryAmbientEndConnectionBundle

/-!
Exact last2/46 original complement SU2 and literal NormalReference/EndReference.

Every mathematical body below was individually whole SOURCE-passed. The old
210-owner actually timed out at120.215s; it provides NO whole or prefix credit.
The former164-owner actually SOURCE-passed at105.711s and is preserved as such.
The stricter136 ->28 ->46 division reduces measured runtime exposure while
leaving the native120s limit and all flags unchanged. No unexecuted strict
phase is called a failure. Every new owner needs its OWN whole SOURCE,
all-owned recursive axiom audit and same-source strict check.

Only imports and outer isolated section names change. Original bodies,
declaration guards, options, hB radius, signs, full B, both ends, allt>1,
all tangent vectors and every original smooth complement section remain.
Previously qualified owners stay external. Each later owner imports only
its immediate exact predecessor, which exports the earlier prerequisites.
SOURCE requires actual PASS receipts for the entire unqualified closure;
strict validation requires the predecessor's actual qualified receipt.
External restore and formal adoption remain separate gates.

No full OffAxis atlas, joint Raw/weighted analysis, cap/Euler/signature/final
intersection, full03.06 or full6-10 completion is asserted by this assembly.
-/


section NormalEndThreeOwnerExactBody14

/-!
Actual complex scalar germs and SU(2) compatibility of the literal restriction
connection. The proof uses the actual smooth ambient section germs already
constructed for EVERY original complement section. The final construction
instantiates all ambient fields with the actual same-object end connection;
no ambient connection, compatibility or section-extension assumption is added
to that final construction.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeOpenSectionExtension NativeActualComplementSectionExtension
open NativeActualComplementConnectionRestriction NativeActualBoundaryEndConnection
open KnotHolonomy.ContractRevision20261027
open NativeActualUnitaryConnectionCompatibility


namespace KnotHolonomy.ContractRevision20261026.NativeComplexSectionGerms

universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (U : TopologicalSpace.Opens M)

def complexExtension (f : U → ℂ) (y : M) : ℂ := by
  classical
  exact if hy : y ∈ U then f ⟨y, hy⟩ else 0

theorem complexExtension_apply (f : U → ℂ) (x : U) : complexExtension U f x.val = f x := by
  simp only [complexExtension, dif_pos x.property]

theorem complexExtension_contMDiffAt (f : U → ℂ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (x : U) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (complexExtension U f) x.val := by
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y : U => complexExtension U f y.val) x := by
    simpa only [complexExtension_apply] using hf x
  exact (contMDiffAt_subtype_iff (U := U) (x := x)).mp h

theorem complexExtension_derivative (f : U → ℂ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (x : U) (v : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (complexExtension U f) x.val
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) x v) = mvfderiv (𝓡 4) f x v := by
  have he : complexExtension U f ∘ (Subtype.val : U → M) = f :=
    funext (complexExtension_apply U f)
  have hi := (contMDiff_subtype_val (I := 𝓡 4) (U := U) (n := ∞)).mdifferentiable (by simp)
  have hd := congrArg (fun g : U → ℂ => mvfderiv (𝓡 4) g x v) he
  rw [mvfderiv_comp x ((complexExtension_contMDiffAt U f hf x).mdifferentiableAt (by simp))
    (hi x)] at hd
  exact hd

/-- An actual global smooth complex function with the same germ, constructed
from the actual smooth bump in U, not supplied as an extension hypothesis. -/
theorem exists_complexSmooth_germ [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (f : U → ℂ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f) (x : U) :
    ∃ F : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ F ∧
      ∀ᶠ y in 𝓝 x.val, F y = complexExtension U f y := by
  have hd : Disjoint (U : Set M)ᶜ ({x.val} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    have he : y = x.val := Set.mem_singleton_iff.mp hyx
    subst y
    exact hy x.property
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      U.isOpen.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  let F (y : M) : ℂ := b y • complexExtension U f y
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ F := by
    intro y
    by_cases hy : y ∈ U
    · exact (b.contMDiff y).smul (complexExtension_contMDiffAt U f hf ⟨y, hy⟩)
    · have hz : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hbsupp h))
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hz] with z hz
      simp only [F, hz, Pi.zero_apply, zero_smul]
  refine ⟨F, hF, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x.val, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x.val))
  filter_upwards [hone] with y hy
  simp only [F, hy, one_smul]

variable (B : NativeSU2Bundle.{u} M)

/-- Complex scalar multiplication is real-manifold differentiable in the
original complex atlas of the same bundle. -/
theorem complex_smul_section_mdifferentiableAt
    (f : M → ℂ) (σ : (y : M) → B.Fiber y) (x : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f x)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)) x) :
    MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, f y • σ y⟩ : TotalSpace SU2Model B.Fiber)) x := by
  let e := trivializationAt SU2Model B.Fiber x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := (e.mdifferentiableAt_section_iff (𝓡 4) σ hx).mp hσ
  apply (e.mdifferentiableAt_section_iff (𝓡 4) (fun y => f y • σ y) hx).mpr
  let L : ℂ →L[ℝ] SU2Model →L[ℝ] SU2Model := ContinuousLinearMap.lsmul ℝ ℂ
  have hm : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (fun y => f y • (e ⟨y, σ y⟩).2) x := by
    simpa only [Function.comp_apply, L, ContinuousLinearMap.lsmul_apply] using
      (L.differentiableAt.mdifferentiableAt.comp x hf).clm_apply hc
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (e.linear ℂ hy).2 (f y) (σ y)

theorem hermitian_mdifferentiableAt [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
    (σ τ : (y : M) → B.Fiber y) (x : M)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)) x)
    (hτ : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, τ y⟩ : TotalSpace SU2Model B.Fiber)) x) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun y => inner ℂ (σ y) (τ y)) x := by
  have hx := NativeActualAmbientUnitaryCover.mem_domain_self B x
  have hs := NativeActualUnitaryLocalConnection.coefficientSection_mdifferentiableAt B x σ hx hσ
  have ht := NativeActualUnitaryLocalConnection.coefficientSection_mdifferentiableAt B x τ hx hτ
  have hm := (modelHermitian.differentiableAt.mdifferentiableAt.comp x hs).clm_apply ht
  apply hm.congr_of_eventuallyEq
  filter_upwards [(NativeActualAmbientUnitaryCover.domain B x).isOpen.mem_nhds hx] with y hy
  simp only [Function.comp_apply, modelHermitian_apply]
  exact (NativeActualUnitaryConnectionCompatibility.coordinateMap_inner B x y hy (σ y) (τ y)).symm

end KnotHolonomy.ContractRevision20261026.NativeComplexSectionGerms

namespace KnotHolonomy.ContractRevision20261026.NativeActualComplementSU2Connection

open NativeComplexSectionGerms
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

theorem actualZeroExtension_mdifferentiableAt (s : ASDConfiguration.Section E)
    (hs : ASDConfiguration.SmoothSection E s) (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, actualComplementZeroExtension G E s y⟩ : TotalSpace SU2Model E.AmbientFiber))
      q.val := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  exact NativeOpenSectionExtension.zeroExtension_mdifferentiableAt E.bundle G.complementOpen s q
    ((hs q).mdifferentiableAt (by simp))

theorem restriction_apply_of_germ (Abar : ASDReference.AmbientConnection E)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : Complement G) (t : (y : Ambient d) → E.AmbientFiber y)
    (ht : ASDReference.SmoothAmbientSection E t)
    (he : ∀ᶠ y in 𝓝 q.val, t y = actualComplementZeroExtension G E s y) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    actualComplementConnection G E Abar s q v =
      Abar t q.val (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rw [actualComplementConnection_apply]
  have hc := Abar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (actualZeroExtension_mdifferentiableAt G E s hs q)
    ((ht q.val).mdifferentiableAt (by simp)) Filter.univ_mem
    (Filter.Eventually.mono he (fun _ h => h.symm))
  exact congrArg (fun L => L
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v)) hc

def restrictedSmoothConnection (Abar : ASDReference.AmbientConnection E) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ (hsm : CovariantDerivative.ContMDiffCovariantDerivative Abar ∞),
    E.SmoothConnection := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro hsm
  exact ⟨actualComplementConnection G E Abar, actualComplementConnection_smooth G E Abar hsm⟩

theorem restrictedComplexLeibniz (Abar : ASDReference.AmbientConnection E) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ (hsm : CovariantDerivative.ContMDiffCovariantDerivative Abar ∞)
    (hSU : ASDReference.AmbientSU2Condition E Abar),
    ASDConfiguration.ComplexLeibniz E (restrictedSmoothConnection G E Abar hsm) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro hsm hSU
  intro f s hf hs q v
  change Complement G at q
  obtain ⟨T, hT, heT⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs q
  obtain ⟨F, hF, heF⟩ := exists_complexSmooth_germ G.complementOpen f hf q
  have hFq : F q.val = f q :=
    (Filter.Eventually.self_of_nhds heF).trans (complexExtension_apply G.complementOpen f q)
  have hTq : T q.val = s q :=
    (Filter.Eventually.self_of_nhds heT).trans (actualComplementZeroExtension_apply G E s q)
  have hmul : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, F y • T y⟩ : TotalSpace SU2Model E.AmbientFiber)) q.val :=
    complex_smul_section_mdifferentiableAt E.bundle F T q.val
      ((hF q.val).mdifferentiableAt (by simp)) ((hT q.val).mdifferentiableAt (by simp))
  have heprod : ∀ᶠ y in 𝓝 q.val,
      F y • T y = actualComplementZeroExtension G E (fun x => f x • s x) y := by
    filter_upwards [heF, heT, G.complementOpen.isOpen.mem_nhds q.property] with y hfY htY hy
    rw [hfY, htY]
    let x : Complement G := ⟨y, hy⟩
    change complexExtension G.complementOpen f x.val •
      actualComplementZeroExtension G E s x.val =
      actualComplementZeroExtension G E (fun p => f p • s p) x.val
    rw [complexExtension_apply, actualComplementZeroExtension_apply,
      actualComplementZeroExtension_apply]
  have hzero : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, actualComplementZeroExtension G E (fun x => f x • s x) y⟩ :
        TotalSpace SU2Model E.AmbientFiber)) q.val := by
    apply hmul.congr_of_eventuallyEq
    filter_upwards [heprod] with y hy
    exact congrArg (fun w : E.AmbientFiber y =>
      (⟨y, w⟩ : TotalSpace SU2Model E.AmbientFiber)) hy.symm
  have hcovProd := Abar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hzero hmul
    Filter.univ_mem (Filter.Eventually.mono heprod (fun _ h => h.symm))
  have heF' : F =ᶠ[𝓝 q.val] complexExtension G.complementOpen f := heF
  have hd : mvfderiv (𝓡 4) F q.val
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) =
      mvfderiv (𝓡 4) f q v := by
    rw [actual_mvfderiv_congr heF']
    exact complexExtension_derivative G.complementOpen f hf q v
  change actualComplementConnection G E Abar (fun x => f x • s x) q v =
    f q • actualComplementConnection G E Abar s q v + (mvfderiv (𝓡 4) f q v) • s q
  rw [actualComplementConnection_apply, hcovProd,
    restriction_apply_of_germ G E Abar s hs q T hT heT v,
    hSU.1 F T hF hT q.val, hFq, hTq, hd]

theorem restrictedHermitian (Abar : ASDReference.AmbientConnection E) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ (hsm : CovariantDerivative.ContMDiffCovariantDerivative Abar ∞)
    (hSU : ASDReference.AmbientSU2Condition E Abar),
    ASDConfiguration.HermitianCompatible E (restrictedSmoothConnection G E Abar hsm) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro hsm hSU
  intro s t hs ht q v
  change Complement G at q
  obtain ⟨S, hS, heS⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs q
  obtain ⟨T, hT, heT⟩ := actualComplementSection_exists_smoothAmbient_germ G E t ht q
  have hSq : S q.val = s q :=
    (Filter.Eventually.self_of_nhds heS).trans (actualComplementZeroExtension_apply G E s q)
  have hTq : T q.val = t q :=
    (Filter.Eventually.self_of_nhds heT).trans (actualComplementZeroExtension_apply G E t q)
  have he : (fun x : Complement G => inner ℂ (s x) (t x)) =ᶠ[𝓝 q]
      ((fun y => inner ℂ (S y) (T y)) ∘ (Subtype.val : Complement G → Ambient d)) := by
    filter_upwards [continuous_subtype_val.continuousAt heS,
      continuous_subtype_val.continuousAt heT] with x hxS hxT
    change S x.val = actualComplementZeroExtension G E s x.val at hxS
    change T x.val = actualComplementZeroExtension G E t x.val at hxT
    rw [actualComplementZeroExtension_apply] at hxS hxT
    exact congrArg₂ (inner ℂ) hxS.symm hxT.symm
  have hpair := hermitian_mdifferentiableAt E.bundle S T q.val
    ((hS q.val).mdifferentiableAt (by simp)) ((hT q.val).mdifferentiableAt (by simp))
  have hi := (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiable
    (by simp)
  change mvfderiv (𝓡 4) (fun x : Complement G => inner ℂ (s x) (t x)) q v =
    inner ℂ (actualComplementConnection G E Abar s q v) (t q) +
      inner ℂ (s q) (actualComplementConnection G E Abar t q v)
  rw [actual_mvfderiv_congr (M := Complement G) he, mvfderiv_comp q hpair (hi q)]
  change mvfderiv (𝓡 4) (fun y => inner ℂ (S y) (T y)) q.val
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) = _
  rw [hSU.2.1 S T hS hT q.val, hSq, hTq,
    restriction_apply_of_germ G E Abar s hs q S hS heS v,
    restriction_apply_of_germ G E Abar t ht q T hT heT v]

theorem restrictedDeterminant (Abar : ASDReference.AmbientConnection E) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ (hsm : CovariantDerivative.ContMDiffCovariantDerivative Abar ∞)
    (hSU : ASDReference.AmbientSU2Condition E Abar),
    ASDConfiguration.DeterminantCompatible E (restrictedSmoothConnection G E Abar hsm) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro hsm hSU
  intro s t hs ht q v
  change Complement G at q
  obtain ⟨S, hS, heS⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs q
  obtain ⟨T, hT, heT⟩ := actualComplementSection_exists_smoothAmbient_germ G E t ht q
  have hSq : S q.val = s q :=
    (Filter.Eventually.self_of_nhds heS).trans (actualComplementZeroExtension_apply G E s q)
  have hTq : T q.val = t q :=
    (Filter.Eventually.self_of_nhds heT).trans (actualComplementZeroExtension_apply G E t q)
  have he : (fun x : Complement G => E.bundle.determinant x.val ![s x, t x]) =ᶠ[𝓝 q]
      ((fun y => E.bundle.determinant y ![S y, T y]) ∘
        (Subtype.val : Complement G → Ambient d)) := by
    filter_upwards [continuous_subtype_val.continuousAt heS,
      continuous_subtype_val.continuousAt heT] with x hxS hxT
    change S x.val = actualComplementZeroExtension G E s x.val at hxS
    change T x.val = actualComplementZeroExtension G E t x.val at hxT
    rw [actualComplementZeroExtension_apply] at hxS hxT
    change E.bundle.determinant x.val ![s x, t x] = E.bundle.determinant x.val ![S x.val, T x.val]
    rw [hxS, hxT]
  have hpair := (E.bundle.determinant_smooth S T hS hT q.val).mdifferentiableAt (by simp)
  have hi := (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiable
    (by simp)
  change mvfderiv (𝓡 4) (fun x : Complement G => E.bundle.determinant x.val ![s x, t x]) q v =
    E.bundle.determinant q.val ![actualComplementConnection G E Abar s q v, t q] +
      E.bundle.determinant q.val ![s q, actualComplementConnection G E Abar t q v]
  rw [actual_mvfderiv_congr (M := Complement G) he, mvfderiv_comp q hpair (hi q)]
  change mvfderiv (𝓡 4) (fun y => E.bundle.determinant y ![S y, T y]) q.val
      (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) = _
  rw [hSU.2.2 S T hS hT q.val, hSq, hTq,
    restriction_apply_of_germ G E Abar s hs q S hS heS v,
    restriction_apply_of_germ G E Abar t ht q T hT heT v]

def restrictedSU2Connection (Abar : ASDReference.AmbientConnection E) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ (hsm : CovariantDerivative.ContMDiffCovariantDerivative Abar ∞)
    (hSU : ASDReference.AmbientSU2Condition E Abar),
    ASDConfiguration.SmoothSU2Connection E := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro hsm hSU
  exact ⟨restrictedSmoothConnection G E Abar hsm,
    restrictedComplexLeibniz G E Abar hsm hSU,
    restrictedHermitian G E Abar hsm hSU,
    restrictedDeterminant G E Abar hsm hSU⟩

/-- The actual end-corrected Abar is instantiated here. Every prerequisite is
the output of the same concrete G/E/B/hB construction, not a new hypothesis. -/
def actualBoundaryRestrictedSU2Connection (nu ell : ℕ)
    (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ASDConfiguration.SmoothSU2Connection E := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  exact restrictedSU2Connection G E (actualBoundaryEndConnection G E nu ell B hB omega)
    (actualBoundaryEndConnection_smooth G E nu ell B hB hnu omega hcompat)
    (actualBoundaryEndConnection_su2 G E nu ell B hB omega)

theorem actualBoundaryRestrictedSU2Connection_apply (nu ell : ℕ)
    (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (s : ASDConfiguration.Section E)
    (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    ∀ v : TangentSpace (𝓡 4) q,
    (actualBoundaryRestrictedSU2Connection G E nu ell B hB hnu omega hcompat).val.val s q v =
      actualBoundaryEndConnection G E nu ell B hB omega (actualComplementZeroExtension G E s)
        q.val (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : LocallyCompactSpace (Complement G) := G.complementOpen.isOpen.locallyCompactSpace
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  intro v
  rfl

end KnotHolonomy.ContractRevision20261026.NativeActualComplementSU2Connection
end
end NormalEndThreeOwnerExactBody14

section NormalEndThreeOwnerExactBody15

/-!
The actual singular correction on the original complement, on the same actual
end-corrected ambient connection and the same B-dependent normal reduction.
The coefficient is MINUS omega times the already fixed eta_B and the original
residue generator. Actual closed-support zero germs supply regularity outside
the frame domain. No new smoothness, extension, connection, or target-equation
assumption is supplied to the final construction.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026
open NativeActualBoundaryRelativeReduction NativeActualBoundaryEndSupport
open NativeActualBoundaryAmbientEndMatrix NativeActualBoundaryEndSphereMatrix
open NativeActualBoundaryEndCoefficient NativeActualEndCorrectionCutoff NativeActualSectionUnitaryFrame
open NativeActualComplementSectionExtension NativeActualComplementConnectionRestriction
open NativeActualComplementSU2Connection NativeActualBoundaryEndConnection
open NativeActualFrameMatrixAction NativeActualFundamentalMatrixAction
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection
open NativeActualAmbientSU2Connection (physicalDeterminant physicalDeterminant_apply)


namespace KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalReference

attribute [local instance] LieRing.ofAssociativeRing
universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
local notation "IH" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model))

/-- Fiber first, tangent second, for the native addOneForm operation. The
matrix coefficient uses the same literal eta_B, with the original minus sign. -/
def actualSingularOneForm (omega : ℝ) (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    E.Fiber q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact ((matrixConjugation E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val).comp
    (((-omega) • actualBoundaryCutoffAngularForm G E nu ell B hB q).smulRight H)).flip

theorem actualSingularOneForm_apply (omega : ℝ) (q : Complement G) (w : E.Fiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      actualSingularOneForm G E nu ell B hB omega q w v =
        frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
          (actualMatrixAction ((-omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) • H)
            (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
              (NativeActualParallelBoundaryReduction.sectionData G E) q.val w)) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  rfl

theorem actualSingularOneForm_complex_smul (omega : ℝ) (q : Complement G)
    (z : ℂ) (w : E.Fiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      actualSingularOneForm G E nu ell B hB omega q (z • w) v =
        z • actualSingularOneForm G E nu ell B hB omega q w v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  exact matrixConjugation_complex_smul E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
    q.val _ z w

theorem actualSingularOneForm_hermitian (omega : ℝ) (q : Complement G)
    (w z : E.Fiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      inner ℂ (actualSingularOneForm G E nu ell B hB omega q w v) z +
        inner ℂ w (actualSingularOneForm G E nu ell B hB omega q z v) = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  exact matrixConjugation_hermitian E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
    q.val _ (su2.smul_mem _ H_mem_su2) w z

theorem actualSingularOneForm_determinant (omega : ℝ) (q : Complement G)
    (w z : E.Fiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      E.bundle.determinant q.val ![actualSingularOneForm G E nu ell B hB omega q w v, z] +
        E.bundle.determinant q.val ![w, actualSingularOneForm G E nu ell B hB omega q z v] = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  exact matrixConjugation_determinant E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
    q.val _ (su2.smul_mem _ H_mem_su2) w z

theorem actualSingularOneForm_zero_of_eta (omega : ℝ) (q : Complement G)
    (hzero : letI := G.ambientCharts; actualBoundaryCutoffAngularForm G E nu ell B hB q = 0)
    (w : E.Fiber q) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      actualSingularOneForm G E nu ell B hB omega q w v = 0 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  simp only [actualSingularOneForm_apply, hzero, ContinuousLinearMap.zero_apply,
    mul_zero, zero_smul, map_zero]

/-- Native smoothness for EVERY original smooth complement section. Inside
the actual frame domain, the existing actual ambient germ is used. Outside
that domain, the already proved CLOSED-support inclusion gives an actual
zero germ of eta_B; pointwise vanishing alone is never used as smoothness. -/
theorem actualSingularOneForm_smooth (omega : ℝ) (s : ASDConfiguration.Section E)
    (hs : ASDConfiguration.SmoothSection E s) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun y : Complement G => TangentSpace (𝓡 4) y →L[ℝ] E.Fiber y)) :=
      Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
        (Model 4) (TangentSpace (𝓡 4) (M := Complement G)) SU2Model E.Fiber
    ContMDiff (𝓡 4) IH ∞
      (fun q => (⟨q, actualSingularOneForm G E nu ell B hB omega q (s q)⟩ :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun q : Complement G => TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q))) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Complement G => TangentSpace (𝓡 4) y →L[ℝ] E.Fiber y)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4) (M := Complement G)) SU2Model E.Fiber
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) (Complement G) => z.proj) := contMDiff_proj _
  have hi := contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)
  have hb := hi.comp hp
  have hEta := actualBoundaryCutoffAngularForm_contMDiff G E nu ell B hB
  have hM : ContMDiff (𝓡 4).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (Complement G) =>
        (-omega * actualBoundaryCutoffAngularForm G E nu ell B hB z.proj z.2) • H) :=
    (contMDiff_const.mul hEta).smul contMDiff_const
  apply (contMDiffOn_univ).mp
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    Set.univ isOpen_univ (fun q => actualSingularOneForm G E nu ell B hB omega q (s q))
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hS : z.proj.val ∈ S.domain
  · obtain ⟨T, hT, heT⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs z.proj
    have hc := coefficientSection_contMDiffOn E.bundle S T hT.contMDiffOn
    have hcAt := (hc _ hS).contMDiffAt (S.domain.isOpen.mem_nhds hS)
    have ha := ((actualMatrixAction.contDiff.contMDiff.comp hM) z).clm_apply
      (hcAt.comp z hb.contMDiffAt)
    let a (y : TangentBundle (𝓡 4) (Complement G)) : SU2Model :=
      actualMatrixAction
        ((-omega * actualBoundaryCutoffAngularForm G E nu ell B hB y.proj y.2) • H)
        (coefficientSection E.bundle S T y.proj.val)
    letI : TopologicalSpace (Ambient d × SU2Model) :=
      @instTopologicalSpaceProd (Ambient d) SU2Model inferInstance inferInstance
    have hF : ContMDiffOn IF IF ∞
        (fun y : Ambient d × SU2Model =>
          (⟨y.1, frameMap E.bundle S y.1 y.2⟩ : TotalSpace SU2Model E.AmbientFiber))
        (Prod.fst ⁻¹' (S.domain : Set (Ambient d))) :=
      frameTotal_contMDiffOn E.bundle S
    have hfAt := (hF (z.proj.val, a z) hS).contMDiffAt
      ((S.domain.isOpen.preimage continuous_fst).mem_nhds hS)
    have hpair : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y : TangentBundle (𝓡 4) (Complement G) => (y.proj.val, a y)) z :=
      hb.contMDiffAt.prodMk ha
    have hframe := hfAt.comp z hpair
    have hpb : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y : TangentBundle (𝓡 4) (Complement G) =>
          (⟨y.proj, frameMap E.bundle S y.proj.val (a y)⟩ : TotalSpace SU2Model E.Fiber)) z :=
      NativeOpenConnectionRestriction.pullbackEvaluation_contMDiffAt E.bundle
        G.complementOpen (fun y => frameMap E.bundle S y.proj.val (a y)) z hframe
    apply hpb.congr_of_eventuallyEq
    filter_upwards [hb.continuous.continuousAt heT] with y hy
    apply congrArg (fun w : E.Fiber y.proj =>
      (⟨y.proj, w⟩ : TotalSpace SU2Model E.Fiber))
    change T y.proj.val = actualComplementZeroExtension G E s y.proj.val at hy
    rw [actualComplementZeroExtension_apply] at hy
    simp only [actualSingularOneForm_apply, a, coefficientSection, hy]
    rfl
  · have hN : z.proj.val ∉ actualBoundaryNormalNeighborhood G E nu ell B hB := by
      intro hn
      exact hS (((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
        (subset_closure hn)).1)
    have he := actualBoundaryCutoffAngularForm_zero_germ_off_neighborhood G E nu ell B hB z.proj hN
    have hzero : ContMDiff (𝓡 4).tangent IF ∞
        (fun y : TangentBundle (𝓡 4) (Complement G) =>
          (⟨y.proj, (0 : E.Fiber y.proj)⟩ : TotalSpace SU2Model E.Fiber)) :=
      (contMDiff_zeroSection ℝ E.Fiber).comp hp
    apply (hzero z).congr_of_eventuallyEq
    filter_upwards [hp.continuous.continuousAt he] with y hy
    change actualBoundaryCutoffAngularForm G E nu ell B hB y.proj = 0 at hy
    exact congrArg (fun w : E.Fiber y.proj =>
      (⟨y.proj, w⟩ : TotalSpace SU2Model E.Fiber))
      (actualSingularOneForm_zero_of_eta G E nu ell B hB omega y.proj hy (s y.proj) y.2)

/-- The actual physical connection, with the singular term subtracted from
literal restriction of the very same end-corrected Abar. -/
def actualBoundaryNativeReference (omega : ℝ) : E.NativeConnection := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact (actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega)).addOneForm
    (actualSingularOneForm G E nu ell B hB omega)

theorem actualBoundaryNativeReference_apply (omega : ℝ) (s : ASDConfiguration.Section E)
    (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      actualBoundaryNativeReference G E nu ell B hB omega s q v =
        actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega) s q v +
          actualSingularOneForm G E nu ell B hB omega q (s q) v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  rfl

theorem actualBoundaryNativeReference_smooth (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    CovariantDerivative.ContMDiffCovariantDerivative
      (actualBoundaryNativeReference G E nu ell B hB omega) ∞ := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  refine ⟨⟨?_⟩⟩
  intro s hs
  have hs' : ASDConfiguration.SmoothSection E s := by
    change ContMDiff (𝓡 4) IF ∞
      (fun q : Complement G => (⟨q, s q⟩ : TotalSpace SU2Model E.Fiber))
    exact contMDiffOn_univ.mp hs
  have h0 := actualComplementConnection_smooth G E
    (actualBoundaryEndConnection G E nu ell B hB omega)
    (actualBoundaryEndConnection_smooth G E nu ell B hB hnu omega hcompat)
  exact (h0.contMDiff.contMDiff hs).add_section
    (actualSingularOneForm_smooth G E nu ell B hB omega s hs').contMDiffOn

def actualBoundarySmoothReference (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) : E.SmoothConnection :=
  ⟨actualBoundaryNativeReference G E nu ell B hB omega,
    actualBoundaryNativeReference_smooth G E nu ell B hB hnu omega hcompat⟩

theorem actualBoundaryReference_complexLeibniz (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    ASDConfiguration.ComplexLeibniz E (actualBoundarySmoothReference G E nu ell B hB hnu omega hcompat) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro f s hf hs q v
  change Complement G at q
  have h0 := (actualBoundaryRestrictedSU2Connection G E nu ell B hB hnu omega hcompat).property.1
    f s hf hs q v
  change actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega)
    (fun x => f x • s x) q v =
    f q • actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega) s q v +
      (mvfderiv (𝓡 4) f q v) • s q at h0
  change actualBoundaryNativeReference G E nu ell B hB omega (fun x => f x • s x) q v =
    f q • actualBoundaryNativeReference G E nu ell B hB omega s q v + (mvfderiv (𝓡 4) f q v) • s q
  rw [actualBoundaryNativeReference_apply, actualBoundaryNativeReference_apply, h0,
    actualSingularOneForm_complex_smul, smul_add]
  abel

theorem actualBoundaryReference_hermitian (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    ASDConfiguration.HermitianCompatible E (actualBoundarySmoothReference G E nu ell B hB hnu omega hcompat) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro s t hs ht q v
  change Complement G at q
  have h0 := (actualBoundaryRestrictedSU2Connection G E nu ell B hB hnu omega hcompat).property.2.1
    s t hs ht q v
  change mvfderiv (𝓡 4) (fun x => inner ℂ (s x) (t x)) q v =
    inner ℂ (actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega) s q v) (t q) +
      inner ℂ (s q) (actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega) t q v) at h0
  change mvfderiv (𝓡 4) (fun x => inner ℂ (s x) (t x)) q v =
    inner ℂ (actualBoundaryNativeReference G E nu ell B hB omega s q v) (t q) +
      inner ℂ (s q) (actualBoundaryNativeReference G E nu ell B hB omega t q v)
  rw [h0, actualBoundaryNativeReference_apply, actualBoundaryNativeReference_apply,
    inner_add_left, inner_add_right]
  have hc := actualSingularOneForm_hermitian G E nu ell B hB omega q (s q) (t q) v
  linear_combination -hc

theorem actualBoundaryReference_determinant (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    ASDConfiguration.DeterminantCompatible E (actualBoundarySmoothReference G E nu ell B hB hnu omega hcompat) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro s t hs ht q v
  change Complement G at q
  have h0 := (actualBoundaryRestrictedSU2Connection G E nu ell B hB hnu omega hcompat).property.2.2
    s t hs ht q v
  change mvfderiv (𝓡 4) (fun x : Complement G => E.bundle.determinant x.val ![s x, t x]) q v =
    E.bundle.determinant q.val ![
      actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega) s q v, t q] +
    E.bundle.determinant q.val ![s q,
      actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega) t q v] at h0
  change mvfderiv (𝓡 4) (fun x : Complement G => E.bundle.determinant x.val ![s x, t x]) q v =
    E.bundle.determinant q.val ![actualBoundaryNativeReference G E nu ell B hB omega s q v, t q] +
    E.bundle.determinant q.val ![s q, actualBoundaryNativeReference G E nu ell B hB omega t q v]
  rw [h0, actualBoundaryNativeReference_apply, actualBoundaryNativeReference_apply]
  simp only [← physicalDeterminant_apply E.bundle q.val, map_add, ContinuousLinearMap.add_apply]
  have hc := actualSingularOneForm_determinant G E nu ell B hB omega q (s q) (t q) v
  simp only [← physicalDeterminant_apply E.bundle q.val] at hc
  linear_combination -hc

/-- One actual original smooth SU2 connection; no target condition is an input. -/
def actualBoundarySU2Reference (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) : ASDConfiguration.SmoothSU2Connection E :=
  ⟨actualBoundarySmoothReference G E nu ell B hB hnu omega hcompat,
    actualBoundaryReference_complexLeibniz G E nu ell B hB hnu omega hcompat,
    actualBoundaryReference_hermitian G E nu ell B hB hnu omega hcompat,
    actualBoundaryReference_determinant G E nu ell B hB hnu omega hcompat⟩

/-- Literal equality with i(2P_B-Id) of the SAME original reduction. -/
theorem actualFrameGenerator_residue
    (q : actualBoundaryNormalNeighborhood G E nu ell B hB) (w : E.AmbientFiber q.val) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    matrixConjugation E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val H w =
      ASDReference.residueAction E (actualBoundaryNormalReduction G E nu ell B hB) q w := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  have hq : q.val ∈ S.domain :=
    ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1
      (subset_closure q.property)).1
  rw [matrixConjugation_apply, actualMatrixAction_generator, map_smul, map_sub, map_smul,
    ← NativeActualParallelBoundaryReduction.firstProjection_apply,
    ← actualBoundaryProjection_frame G E nu ell B hB q,
    frameMap_coordinateMap E.bundle S q.val hq]
  rfl

theorem actualSingularOneForm_eq_residue (omega : ℝ) (q : Complement G) (w : E.Fiber q) :
    letI := Classical.propDecidable
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      actualSingularOneForm G E nu ell B hB omega q w v =
        -(if hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB then
          (omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) •
            ASDReference.residueAction E (actualBoundaryNormalReduction G E nu ell B hB) ⟨q.val, hq⟩ w
          else (0 : E.Fiber q)) := by
  classical
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  by_cases hq : q.val ∈ actualBoundaryNormalNeighborhood G E nu ell B hB
  · rw [dif_pos hq]
    change matrixConjugation E.bundle (NativeActualParallelBoundaryReduction.sectionData G E) q.val
      ((-omega * actualBoundaryCutoffAngularForm G E nu ell B hB q v) • H) w = _
    rw [map_smul, ContinuousLinearMap.smul_apply,
      actualFrameGenerator_residue G E nu ell B hB ⟨q.val, hq⟩ w, neg_mul, neg_smul]
  · have hzero := (actualBoundaryCutoffAngularForm_zero_germ_off_neighborhood
      G E nu ell B hB q hq).self_of_nhds
    rw [dif_neg hq, neg_zero]
    exact actualSingularOneForm_zero_of_eta G E nu ell B hB omega q hzero w v

/-- Exact restriction of any original global smooth ambient section. No
additional global extension is assumed or selected in this equality. -/
theorem actualRestriction_on_ambientSection (omega : ℝ)
    (s : (y : Ambient d) → E.AmbientFiber y) (hs : ASDReference.SmoothAmbientSection E s)
    (q : Complement G) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace (𝓡 4) q,
      actualComplementConnection G E (actualBoundaryEndConnection G E nu ell B hB omega)
        (fun x => s x.val) q v =
      actualBoundaryEndConnection G E nu ell B hB omega s q.val
        (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  have he : ∀ᶠ y in 𝓝 q.val,
      actualComplementZeroExtension G E (fun x => s x.val) y = s y := by
    filter_upwards [G.complementOpen.isOpen.mem_nhds q.property] with y hy
    exact actualComplementZeroExtension_apply G E (fun x => s x.val)
      (⟨y, hy⟩ : Complement G)
  have hzero : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, actualComplementZeroExtension G E (fun x => s x.val) y⟩ :
        TotalSpace SU2Model E.AmbientFiber)) q.val := by
    apply ((hs q.val).mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    exact congrArg (fun w : E.AmbientFiber y => (⟨y, w⟩ : TotalSpace SU2Model E.AmbientFiber)) hy
  have hc := (actualBoundaryEndConnection G E nu ell B hB omega).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hzero ((hs q.val).mdifferentiableAt (by simp)) Filter.univ_mem he
  rw [actualComplementConnection_apply]
  exact congrArg (fun L => L
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Ambient d) q v)) hc

/-- The original literal NormalReferenceEquation on the SAME actual Abar,
SAME original R_B and SAME eta_B, with the original minus convention. -/
theorem actualBoundaryNormalReferenceEquation (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    ASDReference.NormalReferenceEquation E (actualBoundaryNormalReduction G E nu ell B hB) omega
      (actualBoundaryCutoffAngularForm G E nu ell B hB)
      (actualBoundaryEndConnection G E nu ell B hB omega)
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro s hs q v
  change actualBoundaryNativeReference G E nu ell B hB omega (fun x => s x.val) q v = _
  rw [actualBoundaryNativeReference_apply, actualRestriction_on_ambientSection G E nu ell B hB
    omega s hs q v, actualSingularOneForm_eq_residue]
  simp only [sub_eq_add_neg, actualBoundaryNormalReduction_neighborhood]


/-- Both full columns of the SAME frame agree with the already prescribed
original end frame, over the entire original closed end, including the axis. -/
theorem actualOriginalEndFrame (side : Bool) (p : UnitS3 × EndTime) (w : SU2Model) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
        (originalEndWithZero d side p) w =
      if side then E.outer.symmL ℂ (originalEndWithZero d side p) w
      else E.inner.symmL ℂ (originalEndWithZero d side p) w := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  have hc : originalEndWithZero d side p ∈ originalClosedEnd d side := by
    rw [originalClosedEnd_eq_range]
    exact ⟨p, rfl⟩
  have hq : originalEndWithZero d side p ∈ S.domain :=
    (actualClosedEnd_subset_correctionDomain G E side hc).2
  have hf : frameMap E.bundle S (originalEndWithZero d side p) w =
      actualRelativeUnitaryFrame G E ⟨originalEndWithZero d side p, hq⟩ w := by
    simp only [frameMap, dif_pos hq]
    rfl
  rw [hf]
  cases side
  · exact actualRelativeUnitaryFrame_innerEnd G E p hq w
  · exact actualRelativeUnitaryFrame_outerEnd G E p hq w

theorem actualOriginalEndCoefficient_frame (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) (w : SU2Model) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ASDReference.endCoefficient E side (endPoint G side p hp)
      (frameMap E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
        (openEndMap (d := d) side p) w) = w := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have he : originalEndWithZero d side (p.1, positiveTimeToEndTime p.2) =
      openEndMap (d := d) side p := by cases side <;> rfl
  have hf := actualOriginalEndFrame G E side (p.1, positiveTimeToEndTime p.2) w
  erw [he] at hf
  rw [ASDReference.endCoefficient]
  cases side
  · simp only [Bool.false_eq_true, if_false] at hf ⊢
    rw [hf]
    have hm : openEndMap (d := d) false p ∈ E.inner.baseSet :=
      E.inner_end ⟨(p.1, positiveTimeToEndTime p.2), rfl⟩
    erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.inner hm]
    exact E.inner.continuousLinearMapAt_symmL hm w
  · simp only [if_true] at hf ⊢
    rw [hf]
    have hm : openEndMap (d := d) true p ∈ E.outer.baseSet :=
      E.outer_end ⟨(p.1, positiveTimeToEndTime p.2), rfl⟩
    erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hm]
    exact E.outer.continuousLinearMapAt_symmL hm w

theorem actualOriginalEndCoordinateMap (side : Bool) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d))
    (w : E.Fiber (endPoint G side p hp)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
      (NativeActualParallelBoundaryReduction.sectionData G E) (openEndMap (d := d) side p) w =
      ASDReference.endCoefficient E side (endPoint G side p hp) w := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  have hq : openEndMap (d := d) side p ∈ S.domain :=
    (actualClosedEnd_subset_correctionDomain G E side (originalOpenEnd_mem_closedEnd d side p)).2
  have h := actualOriginalEndCoefficient_frame G E side p hp
    (NativeSmoothUnitarySectionConnection.coordinateMap E.bundle S (openEndMap (d := d) side p) w)
  rw [frameMap_coordinateMap E.bundle S _ hq] at h
  exact h.symm

/-- Equality on the original whole positive-time parameter space; both sides
use zero at surface points. Differentiation below is ONLY off the surface. -/
theorem actualOriginalEndSection_composition (side : Bool) (s : ASDConfiguration.Section E) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    coefficientSection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
        (actualComplementZeroExtension G E s) ∘ openEndMap (d := d) side =
      ASDReference.endSection E side s := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  funext p
  by_cases hp : openEndMap (d := d) side p ∉ range (surfaceMap d)
  · rw [ASDReference.endSection, dif_pos hp]
    change NativeSmoothUnitarySectionConnection.coordinateMap E.bundle
      (NativeActualParallelBoundaryReduction.sectionData G E) (endPoint G side p hp).val
        (actualComplementZeroExtension G E s (endPoint G side p hp).val) = _
    rw [actualComplementZeroExtension_apply]
    exact actualOriginalEndCoordinateMap G E side p hp (s (endPoint G side p hp))
  · have hout : openEndMap (d := d) side p ∉ G.complementOpen := hp
    simp only [Function.comp_apply, coefficientSection, actualComplementZeroExtension,
      NativeOpenSectionExtension.zeroExtension, dif_neg hout, map_zero,
      ASDReference.endSection, dif_neg hp]

/-- Actual chain rule for EVERY original smooth complement section. The
ambient zero-extension is differentiated only at the original off-surface point. -/
theorem actualOriginalEndSection_derivative (side : Bool) (s : ASDConfiguration.Section E)
    (hs : ASDConfiguration.SmoothSection E s) (p : UnitS3 × PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace ambientEndModel p,
      mvfderiv (𝓡 4)
        (coefficientSection E.bundle (NativeActualParallelBoundaryReduction.sectionData G E)
          (actualComplementZeroExtension G E s))
        (openEndMap (d := d) side p)
        (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v) =
      mvfderiv ambientEndModel (ASDReference.endSection E side s) p v := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  have hq : openEndMap (d := d) side p ∈ S.domain :=
    (actualClosedEnd_subset_correctionDomain G E side (originalOpenEnd_mem_closedEnd d side p)).2
  have hc := coefficientSection_mdifferentiableAt E.bundle S
    (actualComplementZeroExtension G E s) hq
    (actualZeroExtension_mdifferentiableAt G E s hs (endPoint G side p hp))
  have ho := (NativeCanonicalEndTube.original_openEnd_immersion G side).contMDiff.mdifferentiable (by simp)
  have hd := mvfderiv_comp p hc (ho p)
  rw [actualOriginalEndSection_composition G E side s] at hd
  exact (congrArg (fun L => L v) hd).symm

theorem actualSeamBoundaryPoint_positive (side : Bool) (p : UnitS3 × PositiveTime) :
    actualSeamBoundaryPoint G side (openEndMap (d := d) side p) = p.1 := by
  have he : openEndMap (d := d) side p =
      originalEndWithZero d side (p.1, positiveTimeToEndTime p.2) := by cases side <;> rfl
  rw [he, actualSeamBoundaryPoint_end]

theorem actualSeamBoundaryPoint_positive_differential (side : Bool) (p : UnitS3 × PositiveTime) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    ∀ v : TangentSpace ambientEndModel p,
      mfderiv (𝓡 4) (𝓡 3) (actualSeamBoundaryPoint G side) (openEndMap (d := d) side p)
        (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v) = v.1 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  intro v
  have hq := originalClosedEnd_subset_seam G side (originalOpenEnd_mem_closedEnd d side p)
  have hb := ((actualSeamBoundaryPoint_smooth G side _ hq).contMDiffAt
    ((originalSeamOpen G side).isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have ho := (NativeCanonicalEndTube.original_openEnd_immersion G side).contMDiff.mdifferentiable (by simp)
  have he : actualSeamBoundaryPoint G side ∘ openEndMap (d := d) side =
      (Prod.fst : UnitS3 × PositiveTime → UnitS3) :=
    funext (actualSeamBoundaryPoint_positive G side)
  have hd := congrArg (fun f : UnitS3 × PositiveTime → UnitS3 =>
    mfderiv ambientEndModel (𝓡 3) f p v) he
  rw [mfderiv_comp p hb (ho p), mfderiv_fst] at hd
  exact hd

theorem actualAmbientEndMatrix_positive (omega : ℝ) (side : Bool) (p : UnitS3 × PositiveTime) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace ambientEndModel p,
      actualAmbientEndMatrix G E nu ell B hB omega side (openEndMap (d := d) side p)
        (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v) =
      actualBoundarySphereMatrix G E nu ell B hB omega side p.1 v.1 := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  rw [actualAmbientEndMatrix_apply]
  erw [actualSeamBoundaryPoint_positive_differential, actualSeamBoundaryPoint_positive]

/-- Full prescribed B, both ends, all original t>1 and all original tangents,
for EVERY smooth complement section. The two exact eta_B coefficients cancel
in the same physical frame. No boundary component or temporal condition is dropped. -/
theorem actualBoundaryNativeReference_end (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) (side : Bool)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (p : UnitS3 × PositiveTime) (ht : 1 < p.2.val)
    (hp : openEndMap (d := d) side p ∉ range (surfaceMap d)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    ∀ v : TangentSpace ambientEndModel p,
      ASDReference.endCoefficient E side (endPoint G side p hp)
        (actualBoundaryNativeReference G E nu ell B hB omega s (endPoint G side p hp)
          (endVector G side p hp v)) =
      mvfderiv ambientEndModel (ASDReference.endSection E side s) p v +
        actualMatrixAction ((B side).val (endBoundaryPoint G side p hp)
          (endSpatialVector G side p hp v)) (ASDReference.endSection E side s p) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro v
  let S := NativeActualParallelBoundaryReduction.sectionData G E
  let q := endPoint G side p hp
  have he : originalEndWithZero d side (p.1, positiveTimeToEndTime p.2) =
      openEndMap (d := d) side p := by cases side <;> rfl
  have hA := actualBoundaryEndConnection_wholeEnd G E nu ell B hB omega side
    (actualComplementZeroExtension G E s) p.1 (positiveTimeToEndTime p.2) (le_of_lt ht)
    (mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) side) p v)
  erw [he] at hA
  have hzeroPoint : actualComplementZeroExtension G E s (openEndMap (d := d) side p) =
      s q := actualComplementZeroExtension_apply G E s q
  have hc : NativeSmoothUnitarySectionConnection.coordinateMap E.bundle S q.val (s q) =
      ASDReference.endSection E side s p := by
    rw [ASDReference.endSection, dif_pos hp]
    exact actualOriginalEndCoordinateMap G E side p hp (s q)
  rw [actualBoundaryNativeReference_apply, actualComplementConnection_apply,
    NativeActualInnerConeGlobalProductEnd.originalEndVector_ambient_mfderiv]
  erw [hA, actualSingularOneForm_apply]
  simp only [localConnection, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars, hzeroPoint]
  rw [actualAmbientEndMatrix_positive,
    actualBoundarySphereMatrix_eq_actualEta G E nu ell B hB hnu omega hcompat side p hp v]
  erw [← map_add, ← map_add, actualOriginalEndCoefficient_frame G E side p hp]
  erw [actualOriginalEndSection_derivative G E side s hs p hp v, hc]
  simp only [map_add, ContinuousLinearMap.add_apply, map_smul,
    ContinuousLinearMap.smul_apply, neg_mul, neg_smul, map_neg,
    ContinuousLinearMap.neg_apply]
  abel

/-- The literal original full EndReferenceCondition, proved for the actual
same-object connection. This retains all original section/time/tangent quantifiers. -/
theorem actualBoundaryEndReference (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    ASDReference.EndReferenceCondition E B
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  intro side s hs p ht hp v
  exact actualBoundaryNativeReference_end G E nu ell B hB hnu omega hcompat side s hs p ht hp v

/-- Concrete ambient/complement pair with the same R_B and eta_B. Atlas,
weighted analytic transport and characteristic-number obligations are separate. -/
def actualBoundaryNormalEndData (hnu : nu ≠ 0) (omega : ℝ)
    (hcompat : (nu : ℝ) * omega = (ell : ℝ)) :
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
    letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
    letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
    letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    {P : ASDReference.AmbientConnection E × ASDConfiguration.SmoothSU2Connection E //
      CovariantDerivative.ContMDiffCovariantDerivative P.1 ∞ ∧
      ASDReference.AmbientSU2Condition E P.1 ∧
      ASDReference.ParallelReduction E (actualBoundaryNormalReduction G E nu ell B hB) P.1 ∧
      ASDReference.NormalReferenceEquation E (actualBoundaryNormalReduction G E nu ell B hB) omega
        (actualBoundaryCutoffAngularForm G E nu ell B hB) P.1 P.2 ∧
      ASDReference.EndReferenceCondition E B P.2} := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) := ChartedSpace.locallyCompactSpace (Model 4) _
  letI : ∀ y, NormedAddCommGroup (E.AmbientFiber y) := E.bundle.normedFiber
  letI : TopologicalSpace (TotalSpace SU2Model E.AmbientFiber) := E.bundle.totalTopology
  letI : ∀ y, TopologicalSpace (E.AmbientFiber y) := fun _ => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model E.AmbientFiber := E.bundle.realVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.AmbientFiber (𝓡 4) := E.bundle.smoothVectorBundle
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact ⟨(actualBoundaryEndConnection G E nu ell B hB omega,
      actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat),
    actualBoundaryEndConnection_smooth G E nu ell B hB hnu omega hcompat,
    actualBoundaryEndConnection_su2 G E nu ell B hB omega,
    actualBoundaryEndConnection_parallel G E nu ell B hB omega,
    actualBoundaryNormalReferenceEquation G E nu ell B hB hnu omega hcompat,
    actualBoundaryEndReference G E nu ell B hB hnu omega hcompat⟩

end KnotHolonomy.ContractRevision20261026.NativeActualBoundaryNormalReference
end
end NormalEndThreeOwnerExactBody15

