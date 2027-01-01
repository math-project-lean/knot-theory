import KnotHolonomy.ContractRevision20261027.NativeActualSeedNativeConnectionsBundle

/-!
Exact original bodies for one actual same-object native supplier.
The same original C-A0 tensor, actual joint Gamma regularity, literal ad(Gamma) with original Frobenius/skew-traceless fibers, and actual D0+ad(Gamma) native End/Adjoint derivatives of the same C. Every original global smooth T,s/q/v and MINUS commutator is preserved.

The original non-import bodies, options, complete public types, all quantifiers,
norms, topologies and signs are preserved byte-for-byte in isolated sections.
The already constructed fixed-geometry and preceding native suppliers remain
external owners. Old fragment owners are not imported alongside those owners.

UNEXECUTED new assembly. Historical comments inside exact bodies retain their
creation state; original actual SOURCE receipts govern each input's status.
Actual preceding owner SOURCE and strict gates are required before the matching
new whole SOURCE/qualification steps. A failed strict98 is never an authority.
No native gate or the original 120-second/6000MB/500000-heartbeat ceiling changes.
Full cover, joint Raw GeometryConditions, weighted analytic transport, Thom--Euler,
full03.06 and 6--10 completion remain separate.
-/


section ReferenceNativeExactBody01

/-!
The literal difference C - A0 for the SAME original reference C and seed A0.
The existing restricted seed SU2 laws are instantiated without changing its
native connection. The original full B, hB, nu, ell, omega and compatibility
parameters are retained. Tensoriality uses the native difference construction;
complex linearity and skew-Hermitian compatibility are proved using actual
global smooth sections with prescribed values on the original complement.

No connection, regularity, geometry, commutator, or final conclusion is a new
input. This candidate supplies the actual difference and its fiber algebra.
Joint smoothness of this difference and the actual C-induced End/adjoint shift
are subsequent obligations. Candidate001 failed as a whole; candidate002 repairs
only a beta-reduced value goal and the same product-model notation spelling.
Candidate002 retained one scalar-composition display error; candidate003 uses
the same composition proof and its pointwise definitional equality.
UNEXECUTED; no SOURCE, strict, or adoption credit.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementSeedDerivative NativeActualComplementSU2Connection
open NativeActualBoundaryNormalReference


namespace KnotHolonomy.ContractRevision20261027.NativeActualReferenceConnectionDifference

/- Only a private support lemma; below its actual smooth bundle, point and
fiber values are supplied, with no remaining extension hypothesis. -/
section PrescribedValue
universe uV
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type uV} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]

private theorem exists_global_smooth_value (x : M) (w : V x) :
    ∃ σ : (y : M) → V y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, σ y⟩ : TotalSpace F V)) ∧ σ x = w := by
  obtain ⟨s, hs, hσ⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) F (k := ∞) w
  obtain ⟨U, hUs, hU, hx⟩ := mem_nhds_iff.mp hs
  have hd : Disjoint Uᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  have hglob : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, b y • FiberBundle.extend F w y⟩ : TotalSpace F V)) :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hbsupp
      (hσ.mono hUs)
  refine ⟨fun y => b y • FiberBundle.extend F w y, hglob, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  change b x • FiberBundle.extend F w x = w
  rw [hone.self_of_nhds, one_smul, FiberBundle.extend_apply_self]

end PrescribedValue

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

/-- The exact existing restricted seed with its already proved SU2 laws. -/
def actualSeedSU2Connection : ASDConfiguration.SmoothSU2Connection E := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact restrictedSU2Connection G E (OriginalAmbientSU2ConnectionSeed.initialData E).val
    (OriginalAmbientSU2ConnectionSeed.initialData E).property.1
    (OriginalAmbientSU2ConnectionSeed.initialData E).property.2

theorem actualSeedSU2Connection_native :
    (actualSeedSU2Connection G E).val.val = actualSeedConnection G E := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  rfl

/- This is the original complex-atlas argument on the literal pullback E.
It introduces neither a new bundle nor a smooth complex-scalar-action premise. -/
private theorem complex_const_smul_mdifferentiableAt
    (z : ℂ) (σ : ASDConfiguration.Section E) (q : Complement G)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model E.Fiber)) q) :
    MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, z • σ y⟩ : TotalSpace SU2Model E.Fiber)) q := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  let e := trivializationAt SU2Model E.Fiber q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := (e.mdifferentiableAt_section_iff (𝓡 4) σ hq).mp hσ
  apply (e.mdifferentiableAt_section_iff (𝓡 4) (fun y => z • σ y) hq).mpr
  let L : ℂ →L[ℝ] SU2Model →L[ℝ] SU2Model := ContinuousLinearMap.lsmul ℝ ℂ
  have hm : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model)
      (fun y => z • (e ⟨y, σ y⟩).2) q := by
    have hcomp := (L z).differentiableAt.mdifferentiableAt.comp q hc
    apply hcomp.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun y => by rfl)
  apply hm.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq] with y hy
  exact (e.linear ℂ hy).2 z (σ y)

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
variable (hnu : nu ≠ 0) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))

/-- C minus the SAME original A0, in the native tensoriality construction. -/
def actualReferenceDifference (q : Complement G) :
    E.Fiber q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact CovariantDerivative.difference
    (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val
    (actualSeedConnection G E) q

/-- The difference formula for every pointwise differentiable test section. -/
theorem actualReferenceDifference_apply (σ : ASDConfiguration.Section E)
    (q : Complement G)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model E.Fiber)) q)
    (v : TangentSpace (𝓡 4) q) :
    actualReferenceDifference G E nu ell B hB hnu omega hcompat q (σ q) v =
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val σ q v -
        actualSeedConnection G E σ q v := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have h := IsCovariantDerivativeOn.difference_apply
    (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val.isCovariantDerivativeOnUniv
    (actualSeedConnection G E).isCovariantDerivativeOnUniv (x := q) (σ := σ)
    (by trivial) hσ
  exact congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L v) h

/-- Actual complex linearity, derived from the two actual SU2 connections. -/
theorem actualReferenceDifference_complex_smul (q : Complement G)
    (z : ℂ) (w : E.Fiber q) (v : TangentSpace (𝓡 4) q) :
    actualReferenceDifference G E nu ell B hB hnu omega hcompat q (z • w) v =
      z • actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  obtain ⟨σ, hσ, hw⟩ := exists_global_smooth_value (F := SU2Model) (V := E.Fiber) q w
  have hq := (hσ.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hzq := complex_const_smul_mdifferentiableAt G E z σ q hq
  have hC := (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).property.1
    (fun _ => z) σ contMDiff_const hσ q v
  have hA := (actualSeedSU2Connection G E).property.1
    (fun _ => z) σ contMDiff_const hσ q v
  rw [actualSeedSU2Connection_native] at hA
  simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul, add_zero] at hC hA
  rw [← hw,
    actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat (fun y => z • σ y) q hzq v,
    actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat σ q hq v,
    hC, hA, smul_sub]

/-- The actual difference is skew-Hermitian on every original physical fiber. -/
theorem actualReferenceDifference_skew (q : Complement G)
    (w u : E.Fiber q) (v : TangentSpace (𝓡 4) q) :
    inner ℂ (actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v) u +
      inner ℂ w (actualReferenceDifference G E nu ell B hB hnu omega hcompat q u v) = 0 := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  obtain ⟨σ, hσ, hw⟩ := exists_global_smooth_value (F := SU2Model) (V := E.Fiber) q w
  obtain ⟨τ, hτ, hu⟩ := exists_global_smooth_value (F := SU2Model) (V := E.Fiber) q u
  have hsq := (hσ.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have htq := (hτ.contMDiffAt (x := q)).mdifferentiableAt (by simp)
  have hC := (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).property.2.1
    σ τ hσ hτ q v
  have hA := (actualSeedSU2Connection G E).property.2.1 σ τ hσ hτ q v
  rw [actualSeedSU2Connection_native] at hA
  have he :
      inner ℂ ((actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val σ q v) (τ q) +
        inner ℂ (σ q) ((actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val τ q v) =
      inner ℂ (actualSeedConnection G E σ q v) (τ q) +
        inner ℂ (σ q) (actualSeedConnection G E τ q v) := hC.symm.trans hA
  rw [← hw, ← hu,
    actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat σ q hsq v,
    actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat τ q htq v,
    inner_sub_left, inner_sub_right]
  calc
    _ = (inner ℂ ((actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val σ q v) (τ q) +
          inner ℂ (σ q) ((actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val τ q v)) -
        (inner ℂ (actualSeedConnection G E σ q v) (τ q) +
          inner ℂ (σ q) (actualSeedConnection G E τ q v)) := by abel
    _ = 0 := sub_eq_zero.mpr he

/-- The same actual difference as a genuine complex continuous endomorphism. -/
def actualReferenceDifferenceEnd (q : Complement G) (v : TangentSpace (𝓡 4) q) :
    E.Fiber q →L[ℂ] E.Fiber q := by
  let L : E.Fiber q →ₗ[ℂ] E.Fiber q := {
    toFun := fun w => actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v
    map_add' := by
      intro w u
      simp only [map_add, ContinuousLinearMap.add_apply]
    map_smul' := by
      intro z w
      exact actualReferenceDifference_complex_smul G E nu ell B hB hnu omega hcompat q z w v }
  exact L.toContinuousLinearMap

theorem actualReferenceDifferenceEnd_apply (q : Complement G)
    (v : TangentSpace (𝓡 4) q) (w : E.Fiber q) :
    actualReferenceDifferenceEnd G E nu ell B hB hnu omega hcompat q v w =
      actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v := rfl

end KnotHolonomy.ContractRevision20261027.NativeActualReferenceConnectionDifference
end
end ReferenceNativeExactBody01

section ReferenceNativeExactBody02

/-!
Joint regularity of the literal SAME C - A0 on the original complement.
The two original native smoothness laws are used only on genuine global
smooth sections. An actual smooth bump globalizes each original local frame
section without changing its germ, so the native difference identity supplies
its local coefficients. Finite-dimensional evaluation then proves smoothness
in the original Hom(E,Hom(TM,E)) total topology, including every fiber value.

No regularity premise or new connection/seed/partition is an output input.
The original C and A0, B/hB/nu/ell/omega/compatibility, real derivative order
infinity, physical fibers and all points/tangent values are retained.
This does not yet construct the C-induced End/adjoint shift, joint Raw,
weighted transport or any completion of the full contracts. UNEXECUTED.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementSeedDerivative NativeActualBoundaryNormalReference
open NativeActualReferenceConnectionDifference


namespace KnotHolonomy.ContractRevision20261027.NativeActualReferenceDifferenceRegularity

/- These private native calculus facts are fully instantiated below with the
same actual C and seed A0. No such smoothness or extension premise remains
in the public statements. -/
section NativeDifferenceRegularity
universe uV
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type uV} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]

private theorem globalize_local_section (U : Set M) (hU : IsOpen U)
    (x : M) (hx : x ∈ U) (σ : (y : M) → V y)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) U) :
    ∃ τ : (y : M) → V y,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, τ y⟩ : TotalSpace F V)) ∧
      ∀ᶠ y in 𝓝 x, τ y = σ y := by
  have hd : Disjoint Uᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, hb⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  have hglob : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, b y • σ y⟩ : TotalSpace F V)) :=
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hbsupp hσ
  refine ⟨fun y => b y • σ y, hglob, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

private theorem native_difference_contMDiff
    (C A : CovariantDerivative (𝓡 4) F V)
    (hC : CovariantDerivative.ContMDiffCovariantDerivative C ∞)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F →L[ℝ] Model 4 →L[ℝ] F)) ∞
      (fun y => (⟨y, CovariantDerivative.difference C A y⟩ :
        TotalSpace (F →L[ℝ] Model 4 →L[ℝ] F)
          (fun y => V y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] V y))) := by
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, F →L[ℝ] Model 4 →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates F V (Model 4 →L[ℝ] F)
      (fun y => TangentSpace (𝓡 4) y →L[ℝ] V y) x y x y
        (CovariantDerivative.difference C A y)) x
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hframe : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, e.symmL ℝ y w⟩ : TotalSpace F V)) e.baseSet := by
    have hh := (e.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := w)))
      (fun y hy => e.mem_target.mpr hy)
    apply hh.congr
    intro y hy
    simpa only [Function.comp_apply, id_eq, e.symmL_apply hy] using e.mk_symm hy w
  obtain ⟨τ, hτ, hgerm⟩ := globalize_local_section e.baseSet e.open_baseSet x hx
    (fun y => e.symmL ℝ y w) hframe
  have hCt : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] F)) ∞
      (fun y => (⟨y, C τ y⟩ : TotalSpace (Model 4 →L[ℝ] F)
        (fun y => TangentSpace (𝓡 4) y →L[ℝ] V y))) :=
    contMDiffOn_univ.mp (hC.contMDiff.contMDiff (by simpa using hτ.contMDiffOn))
  have hAt : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] F)) ∞
      (fun y => (⟨y, A τ y⟩ : TotalSpace (Model 4 →L[ℝ] F)
        (fun y => TangentSpace (𝓡 4) y →L[ℝ] V y))) :=
    contMDiffOn_univ.mp (hA.contMDiff.contMDiff (by simpa using hτ.contMDiffOn))
  have hvalue : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] F)) ∞
      (fun y => (⟨y, CovariantDerivative.difference C A y (e.symmL ℝ y w)⟩ :
        TotalSpace (Model 4 →L[ℝ] F)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] V y))) x := by
    apply (hCt.sub_section hAt).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [hgerm] with y hy
    apply congrArg (fun L : TangentSpace (𝓡 4) y →L[ℝ] V y =>
      (⟨y, L⟩ : TotalSpace (Model 4 →L[ℝ] F)
        (fun y => TangentSpace (𝓡 4) y →L[ℝ] V y)))
    rw [← hy]
    exact IsCovariantDerivativeOn.difference_apply C.isCovariantDerivativeOnUniv
      A.isCovariantDerivativeOnUniv (x := y) (σ := τ) (by trivial)
      ((hτ.contMDiffAt (x := y)).mdifferentiableAt (by simp))
  have hc := (Bundle.contMDiffAt_section x).mp hvalue
  apply hc.congr_of_eventuallyEq
  let ev := trivializationAt (Model 4 →L[ℝ] F)
    (fun y => TangentSpace (𝓡 4) y →L[ℝ] V y) x
  have hxv : x ∈ ev.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  filter_upwards [ev.open_baseSet.mem_nhds hxv] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ ev hy _

end NativeDifferenceRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
variable (hnu : nu ≠ 0) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))

/-- The SAME actual tensor C - A0 is jointly smooth in the original Hom topology. -/
theorem actualReferenceDifference_contMDiff :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) ((𝓡 4).prod
      𝓘(ℝ, SU2Model →L[ℝ] Model 4 →L[ℝ] SU2Model)) ∞
      (fun q => (⟨q, actualReferenceDifference G E nu ell B hB hnu omega hcompat q⟩ :
        TotalSpace (SU2Model →L[ℝ] Model 4 →L[ℝ] SU2Model)
          (fun q : Complement G => E.Fiber q →L[ℝ]
            TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q))) := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  exact native_difference_contMDiff
    (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val
    (actualSeedConnection G E)
    (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.property
    (actualSeedConnection_smooth G E)

/-- All physical fiber values jointly, with the output retaining every tangent
argument as the original continuous linear map, on the FULL complement bundle. -/
theorem actualReferenceDifference_evaluation_contMDiff :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model)) ∞
      (fun p : TotalSpace SU2Model E.Fiber =>
        (⟨p.proj, actualReferenceDifference G E nu ell B hB hnu omega hcompat
          p.proj p.snd⟩ : TotalSpace (Model 4 →L[ℝ] SU2Model)
            (fun q : Complement G => TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q))) := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  have hp : ContMDiff ((𝓡 4).prod 𝓘(ℝ, SU2Model)) (𝓡 4) ∞
      (fun p : TotalSpace SU2Model E.Fiber => p.proj) := Bundle.contMDiff_proj E.Fiber
  have hh := (actualReferenceDifference_contMDiff G E nu ell B hB hnu omega hcompat).comp hp
  exact hh.clm_bundle_apply contMDiff_id

/-- The original complex endomorphism acts by this SAME native real tensor. -/
theorem actualReferenceDifferenceEnd_restrictScalars (q : Complement G)
    (v : TangentSpace (𝓡 4) q) :
    (actualReferenceDifferenceEnd G E nu ell B hB hnu omega hcompat q v).restrictScalars ℝ =
      (((ContinuousLinearMap.coeLM ℝ).comp
        (actualReferenceDifference G E nu ell B hB hnu omega hcompat q).toLinearMap).flip v).toContinuousLinearMap := by
  ext w
  rfl

end KnotHolonomy.ContractRevision20261027.NativeActualReferenceDifferenceRegularity
end
end ReferenceNativeExactBody02

section ReferenceNativeExactBody03

/-!
The actual commutator one-form of the SAME prescribed C minus the SAME A0.
It acts on the original normalized Frobenius End fibers and preserves the
original traceless skew-Hermitian Adjoint fibers. Complex linearity and the
skew law are supplied by the actual two SU(2) connections, not assumed.

Every original B/hB/nu/ell/omega, physical point, tangent and fiber value is
retained. No norm or total topology is replaced. The finite-dimensional
continuous-linear packaging is on those same fibers. This algebraic supplier
alone does not assert joint smoothness, the shifted native derivative, Raw,
weighted transport, full CoverConnectionCondition or full-contract completion.
UNEXECUTED: actual SOURCE and subsequent strict/adoption gates are separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualReferenceConnectionDifference


namespace KnotHolonomy.ContractRevision20261027.NativeActualReferenceCommutatorTensor

section LiteralCommutator
universe uV
variable {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

private def operatorCommutator (γ : ASDAdjoint.FrobeniusEnd V) :
    ASDAdjoint.FrobeniusEnd V →L[ℝ] ASDAdjoint.FrobeniusEnd V :=
  LinearMap.toContinuousLinearMap {
    toFun T := (ASDAdjoint.FrobeniusEnd.toEnd V γ).comp (ASDAdjoint.FrobeniusEnd.toEnd V T) -
      (ASDAdjoint.FrobeniusEnd.toEnd V T).comp (ASDAdjoint.FrobeniusEnd.toEnd V γ)
    map_add' T S := by
      change (ASDAdjoint.FrobeniusEnd.toEnd V γ).comp (T + S) -
          (T + S).comp (ASDAdjoint.FrobeniusEnd.toEnd V γ) =
        ((ASDAdjoint.FrobeniusEnd.toEnd V γ).comp T - T.comp (ASDAdjoint.FrobeniusEnd.toEnd V γ)) +
        ((ASDAdjoint.FrobeniusEnd.toEnd V γ).comp S - S.comp (ASDAdjoint.FrobeniusEnd.toEnd V γ))
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
      abel
    map_smul' r T := by
      apply ContinuousLinearMap.ext
      intro w
      change (ASDAdjoint.FrobeniusEnd.toEnd V γ)
          ((r : ℂ) • ASDAdjoint.FrobeniusEnd.toEnd V T w) -
        (r : ℂ) • ASDAdjoint.FrobeniusEnd.toEnd V T (ASDAdjoint.FrobeniusEnd.toEnd V γ w) =
        (r : ℂ) • ((ASDAdjoint.FrobeniusEnd.toEnd V γ) (ASDAdjoint.FrobeniusEnd.toEnd V T w) -
          ASDAdjoint.FrobeniusEnd.toEnd V T (ASDAdjoint.FrobeniusEnd.toEnd V γ w))
      rw [map_smul, smul_sub] }

private def operatorCommutatorL : ASDAdjoint.FrobeniusEnd V →L[ℝ]
    (ASDAdjoint.FrobeniusEnd V →L[ℝ] ASDAdjoint.FrobeniusEnd V) :=
  LinearMap.toContinuousLinearMap {
    toFun := operatorCommutator
    map_add' γ δ := by
      apply ContinuousLinearMap.ext
      intro T
      change ((ASDAdjoint.FrobeniusEnd.toEnd V γ) + ASDAdjoint.FrobeniusEnd.toEnd V δ).comp T -
          T.comp ((ASDAdjoint.FrobeniusEnd.toEnd V γ) + ASDAdjoint.FrobeniusEnd.toEnd V δ) =
        ((ASDAdjoint.FrobeniusEnd.toEnd V γ).comp T - T.comp (ASDAdjoint.FrobeniusEnd.toEnd V γ)) +
        ((ASDAdjoint.FrobeniusEnd.toEnd V δ).comp T - T.comp (ASDAdjoint.FrobeniusEnd.toEnd V δ))
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      abel
    map_smul' r γ := by
      apply ContinuousLinearMap.ext
      intro T
      apply ContinuousLinearMap.ext
      intro w
      change (r : ℂ) • (ASDAdjoint.FrobeniusEnd.toEnd V γ) (ASDAdjoint.FrobeniusEnd.toEnd V T w) -
        ASDAdjoint.FrobeniusEnd.toEnd V T ((r : ℂ) • ASDAdjoint.FrobeniusEnd.toEnd V γ w) =
        (r : ℂ) • ((ASDAdjoint.FrobeniusEnd.toEnd V γ) (ASDAdjoint.FrobeniusEnd.toEnd V T w) -
          ASDAdjoint.FrobeniusEnd.toEnd V T (ASDAdjoint.FrobeniusEnd.toEnd V γ w))
      rw [map_smul, smul_sub] }

private theorem operatorCommutator_skew (γ T : V →L[ℂ] V)
    (hγ : star γ = -γ) (hT : star T = -T) :
    star (γ * T - T * γ) = -(γ * T - T * γ) := by
  rw [star_sub, star_mul, star_mul, hγ, hT, neg_mul_neg, neg_mul_neg, neg_sub]

end LiteralCommutator

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
variable (hnu : nu ≠ 0) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))

/-- The literal complex operator of the actual difference is skew-adjoint. -/
theorem actualReferenceDifferenceEnd_adjoint (q : Complement G)
    (v : TangentSpace (𝓡 4) q) :
    (actualReferenceDifferenceEnd G E nu ell B hB hnu omega hcompat q v).adjoint =
      -actualReferenceDifferenceEnd G E nu ell B hB hnu omega hcompat q v := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ w (actualReferenceDifference G E nu ell B hB hnu omega hcompat q u v) =
    inner ℂ (-actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v) u
  rw [inner_neg_left]
  exact eq_neg_of_add_eq_zero_right
    (actualReferenceDifference_skew G E nu ell B hB hnu omega hcompat q w u v)

private def differenceEndOneForm (q : Complement G) :
    TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.FrobeniusEnd (E.Fiber q) := by
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := by
    change FiniteDimensional ℝ (Model 4)
    infer_instance
  exact LinearMap.toContinuousLinearMap {
    toFun v := (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).symm
      (actualReferenceDifferenceEnd G E nu ell B hB hnu omega hcompat q v)
    map_add' v w := by
      apply ContinuousLinearMap.ext
      intro x
      change actualReferenceDifference G E nu ell B hB hnu omega hcompat q x (v + w) =
        actualReferenceDifference G E nu ell B hB hnu omega hcompat q x v +
          actualReferenceDifference G E nu ell B hB hnu omega hcompat q x w
      exact map_add _ v w
    map_smul' r v := by
      apply ContinuousLinearMap.ext
      intro x
      change actualReferenceDifference G E nu ell B hB hnu omega hcompat q x (r • v) =
        (r : ℂ) • actualReferenceDifference G E nu ell B hB hnu omega hcompat q x v
      exact (map_smul (actualReferenceDifference G E nu ell B hB hnu omega hcompat q x) r v).trans
        (IsScalarTower.algebraMap_smul ℂ r _).symm }

/-- The actual tensor ad(C-A0), with the original Frobenius norm on both End
fibers. Its tangent and fiber arguments are both continuous real linear. -/
def actualReferenceEndCorrection (q : Complement G) :
    ASDWeightedGauge.EndFiber E q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ]
      ASDWeightedGauge.EndFiber E q := by
  let L : TangentSpace (𝓡 4) q →L[ℝ]
      (ASDWeightedGauge.EndFiber E q →L[ℝ] ASDWeightedGauge.EndFiber E q) :=
    operatorCommutatorL.comp (differenceEndOneForm G E nu ell B hB hnu omega hcompat q)
  exact LinearMap.toContinuousLinearMap {
    toFun T := (ContinuousLinearMap.apply ℝ (ASDWeightedGauge.EndFiber E q) T).comp L
    map_add' T S := by
      apply ContinuousLinearMap.ext
      intro v
      change L v (T + S) = L v T + L v S
      exact map_add _ T S
    map_smul' r T := by
      apply ContinuousLinearMap.ext
      intro v
      change L v (r • T) = r • L v T
      exact map_smul _ r T }

/-- Literal MINUS commutator on every original physical fiber value. -/
theorem actualReferenceEndCorrection_apply (q : Complement G)
    (T : ASDWeightedGauge.EndFiber E q) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q) :
    ASDAdjoint.FrobeniusEnd.toEnd _
      (actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q T v) w =
      actualReferenceDifference G E nu ell B hB hnu omega hcompat q
        (ASDAdjoint.FrobeniusEnd.toEnd _ T w) v -
      ASDAdjoint.FrobeniusEnd.toEnd _ T
        (actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v) := rfl

private theorem actualCommutator_mem_adjoint (q : Complement G)
    (T : ASDAdjoint.Fiber E q) (v : TangentSpace (𝓡 4) q) :
    actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q T.val v ∈
      ASDAdjoint.adjointSubmodule (E.Fiber q) := by
  let γ := actualReferenceDifferenceEnd G E nu ell B hB hnu omega hcompat q v
  have hγ : star γ = -γ :=
    actualReferenceDifferenceEnd_adjoint G E nu ell B hB hnu omega hcompat q v
  have hT : star (ASDAdjoint.AdjointFiber.toEnd _ T) =
      -ASDAdjoint.AdjointFiber.toEnd _ T := T.property.1
  constructor
  · change star (γ * ASDAdjoint.AdjointFiber.toEnd _ T -
      ASDAdjoint.AdjointFiber.toEnd _ T * γ) =
      -(γ * ASDAdjoint.AdjointFiber.toEnd _ T - ASDAdjoint.AdjointFiber.toEnd _ T * γ)
    exact operatorCommutator_skew γ (ASDAdjoint.AdjointFiber.toEnd _ T) hγ hT
  · change LinearMap.trace ℂ (E.Fiber q)
      (γ.toLinearMap * (ASDAdjoint.AdjointFiber.toEnd _ T).toLinearMap -
        (ASDAdjoint.AdjointFiber.toEnd _ T).toLinearMap * γ.toLinearMap) = 0
    rw [map_sub, LinearMap.trace_mul_comm, sub_self]

/-- The SAME literal ad(C-A0) restricted to the ORIGINAL traceless
skew-Hermitian submodule, with its original half-trace norm. -/
def actualReferenceAdjointCorrection (q : Complement G) :
    ASDAdjoint.Fiber E q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q :=
  LinearMap.toContinuousLinearMap {
    toFun T :=
      (actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q T.val).codRestrict
        (ASDAdjoint.adjointSubmodule (E.Fiber q))
        (actualCommutator_mem_adjoint G E nu ell B hB hnu omega hcompat q T)
    map_add' T S := by
      apply ContinuousLinearMap.ext
      intro v
      apply Subtype.ext
      change actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q (T.val + S.val) v =
        actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q T.val v +
          actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q S.val v
      simp only [map_add, ContinuousLinearMap.add_apply]
    map_smul' r T := by
      apply ContinuousLinearMap.ext
      intro v
      apply Subtype.ext
      change actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q (r • T.val) v =
        r • actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q T.val v
      simp only [map_smul, ContinuousLinearMap.smul_apply] }

theorem actualReferenceAdjointCorrection_apply (q : Complement G)
    (T : ASDAdjoint.Fiber E q) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _
      (actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat q T v) w =
      actualReferenceDifference G E nu ell B hB hnu omega hcompat q
        (ASDAdjoint.AdjointFiber.toEnd _ T w) v -
      ASDAdjoint.AdjointFiber.toEnd _ T
        (actualReferenceDifference G E nu ell B hB hnu omega hcompat q w v) := rfl

end KnotHolonomy.ContractRevision20261027.NativeActualReferenceCommutatorTensor
end
end ReferenceNativeExactBody03

section ReferenceNativeExactBody04

/-!
Actual native End and Adjoint derivatives of the SAME prescribed reference C,
on the SAME already-constructed fixed-topology H and J. The original seed
derivatives D0 are reused, and the added one-form is exactly ad(C-A0).

Joint regularity is supplied from the actual native difference tensor, actual
joint unitary frames and the original Hom action. Finite-dimensional left
inverses detect regularity in those same local coordinates; they do not replace
the original fibers, topology, norm or pointwise commutator. No smoothness,
native derivative, joint compatibility or output equation is assumed.

The native predicates retain every original globally smooth T and s, every
point and tangent, and the original MINUS commutator. All original B, hB,
radii through that B-dependent reference, nu/ell/omega/compatibility are kept.
Full cover coefficient/frame comparison, joint Raw and weighted transport,
Thom--Euler and full-contract completion remain separate. UNEXECUTED.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Set Function Filter Topology Bundle Manifold
open scoped Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDSectors
open KnotHolonomy.ContractRevision20261026
open KnotHolonomy.ContractRevision20261027
open NativeActualComplementUnitaryCover NativeActualEndConjugationTransitions
open NativeActualEndLocalCoordinates NativeActualFixedEndCharts
open NativeActualEndAdjointGeometry NativeActualComplementSeedDerivative
open NativeActualSeedInducedConnections NativeActualBoundaryNormalReference
open NativeActualReferenceConnectionDifference NativeActualReferenceDifferenceRegularity
open NativeActualReferenceCommutatorTensor


namespace KnotHolonomy.ContractRevision20261027.NativeActualReferenceInducedConnections

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

section ActualFiberAliases
variable {G}
private abbrev Frob := ASDWeightedGauge.EndModel
private abbrev Adj := ASDAdjoint.AdjointModel
private abbrev EndF := ASDWeightedGauge.EndFiber E
private abbrev AdjF := ASDAdjoint.Fiber E
private abbrev EndTotal := TotalSpace Frob (EndF E)
private abbrev AdjTotal := TotalSpace Adj (AdjF E)
private abbrev VTotal := TotalSpace SU2Model E.Fiber
private abbrev ROp := SU2Model →L[ℝ] SU2Model
end ActualFiberAliases
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

/- Every dictionary below is literally an existing G/E/H/J dictionary. No
new total-space topology or substitute smooth bundle is defined here. -/

section ActualFamilyDetection
variable {M EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)

private theorem endFamily_contMDiffAt
    (b : M → Complement G) (T : (y : M) → EndF E (b y)) (x : M) :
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
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
    letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
    letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
    ContMDiffAt I (𝓡 4) ∞ b x →
    (∀ w : SU2Model, ContMDiffAt I IF ∞
      (fun y => (⟨b y, ASDAdjoint.FrobeniusEnd.toEnd _ (T y)
        (actualFrameMap G E (b x) (b y) w)⟩ : VTotal E)) x) →
    ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (fun y => (⟨b y, T y⟩ : EndTotal E)) x := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
  letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
  letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
  intro hb hact
  let a := b x
  let e := actualEndTrivialization G E a
  letI : MemTrivializationAtlas e := ⟨⟨a, rfl⟩⟩
  have ha : a ∈ actualDomain G E a := actualDomain_self G E a
  have he : (⟨b x, T x⟩ : EndTotal E) ∈ e.source := e.mem_source.mpr ha
  apply (e.contMDiffAt_iff (IM := I) (IB := 𝓡 4) (n := ∞)
    (f := fun y => (⟨b y, T y⟩ : EndTotal E)) (x₀ := x) he).mpr
  refine ⟨hb, ?_⟩
  let L := fun y => actualEndModelInclusion (actualEndCoordinatesL G E a (b y) (T y))
  have hL : ContMDiffAt I 𝓘(ℝ, ROp) ∞ L x := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro w
    let px : VTotal E := ⟨a, ASDAdjoint.FrobeniusEnd.toEnd _ (T x)
      (actualFrameMap G E a a w)⟩
    have hc := (((actualCoordinatesTotal_contMDiffOn G E a) px ha).contMDiffAt
      (((actualDomain G E a).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds ha)).comp x (hact w)
    apply hc.snd.congr_of_eventuallyEq
    filter_upwards [hb.continuousAt ((actualDomain G E a).isOpen.mem_nhds ha)] with y hy
    change b y ∈ actualDomain G E a at hy
    change actualEndModelInclusion (actualEndCoordinatesL G E a (b y) (T y)) w =
      actualCoordinateMap G E a (b y)
        (ASDAdjoint.FrobeniusEnd.toEnd _ (T y) (actualFrameMap G E a (b y) w))
    rw [actualCoordinates_on_domain G E a ⟨b y, hy⟩,
      actualFrameMap_on_domain G E a ⟨b y, hy⟩]
    simp only [actualEndCoordinatesL, dif_pos hy]
    rfl
  have hR := actualEndModelRetraction.contDiff.contDiffAt.contMDiffAt.comp x hL
  apply hR.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y =>
    (actualEndModelRetraction_inclusion (actualEndCoordinatesL G E a (b y) (T y))).symm

private theorem adjointFamily_contMDiffAt
    (b : M → Complement G) (T : (y : M) → AdjF E (b y)) (x : M) :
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
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
    letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
    letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
    ContMDiffAt I (𝓡 4) ∞ b x →
    (∀ w : SU2Model, ContMDiffAt I IF ∞
      (fun y => (⟨b y, ASDAdjoint.AdjointFiber.toEnd _ (T y)
        (actualFrameMap G E (b x) (b y) w)⟩ : VTotal E)) x) →
    ContMDiffAt I ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun y => (⟨b y, T y⟩ : AdjTotal E)) x := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
  letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
  letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
  intro hb hact
  let a := b x
  let e := actualAdjointTrivialization G E a
  letI : MemTrivializationAtlas e := ⟨⟨a, rfl⟩⟩
  have ha : a ∈ actualDomain G E a := actualDomain_self G E a
  have he : (⟨b x, T x⟩ : AdjTotal E) ∈ e.source := e.mem_source.mpr ha
  apply (e.contMDiffAt_iff (IM := I) (IB := 𝓡 4) (n := ∞)
    (f := fun y => (⟨b y, T y⟩ : AdjTotal E)) (x₀ := x) he).mpr
  refine ⟨hb, ?_⟩
  let L := fun y => ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
    (actualAdjointCoordinatesL G E a (b y) (T y))
  have hL : ContMDiffAt I 𝓘(ℝ, ROp) ∞ L x := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro w
    let px : VTotal E := ⟨a, ASDAdjoint.AdjointFiber.toEnd _ (T x)
      (actualFrameMap G E a a w)⟩
    have hc := (((actualCoordinatesTotal_contMDiffOn G E a) px ha).contMDiffAt
      (((actualDomain G E a).isOpen.preimage
        (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds ha)).comp x (hact w)
    apply hc.snd.congr_of_eventuallyEq
    filter_upwards [hb.continuousAt ((actualDomain G E a).isOpen.mem_nhds ha)] with y hy
    change b y ∈ actualDomain G E a at hy
    change ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
        (actualAdjointCoordinatesL G E a (b y) (T y)) w =
      actualCoordinateMap G E a (b y)
        (ASDAdjoint.AdjointFiber.toEnd _ (T y) (actualFrameMap G E a (b y) w))
    rw [actualCoordinates_on_domain G E a ⟨b y, hy⟩,
      actualFrameMap_on_domain G E a ⟨b y, hy⟩]
    simp only [actualAdjointCoordinatesL, dif_pos hy]
    rfl
  have hR := actualAdjointModelRetraction.contDiff.contDiffAt.contMDiffAt.comp x hL
  apply hR.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun y =>
    (actualAdjointModelRetraction_inclusion (actualAdjointCoordinatesL G E a (b y) (T y))).symm

end ActualFamilyDetection

variable (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
variable (hB : ASDReference.BoundaryNormalForm nu ell B)
variable (hnu : nu ≠ 0) (omega : ℝ) (hcompat : (nu : ℝ) * omega = (ell : ℝ))

private theorem endCorrection_smoothSection (T : (q : Complement G) → EndF E q) :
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
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
    letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
    letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (fun q => (⟨q, T q⟩ : EndTotal E)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] Frob)) ∞
      (fun q => (⟨q, actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q (T q)⟩ :
        TotalSpace (Model 4 →L[ℝ] Frob)
          (fun q : Complement G => TangentSpace (𝓡 4) q →L[ℝ] EndF E q))) := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
  letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
  letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
  intro hT
  have hTI := (actualEndGeometry G E).inclusion_smooth.comp hT
  have hΓ := actualReferenceDifference_contMDiff G E nu ell B hB hnu omega hcompat
  have hev : ContMDiff (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
      (fun z : TangentBundle (𝓡 4) (Complement G) =>
        (⟨z.proj, actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat
          z.proj (T z.proj) z.snd⟩ : EndTotal E)) := by
    intro z
    have hb : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
        (fun y : TangentBundle (𝓡 4) (Complement G) => y.proj) z :=
      (Bundle.contMDiff_proj (TangentSpace (𝓡 4) (M := Complement G))).contMDiffAt
    apply endFamily_contMDiffAt G E (𝓡 4).tangent
      (fun y : TangentBundle (𝓡 4) (Complement G) => y.proj)
      (fun y => actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat
        y.proj (T y.proj) y.snd) z hb
    intro w
    have ha : z.proj ∈ actualDomain G E z.proj := actualDomain_self G E z.proj
    have hframe := (((actualFrameTotal_contMDiffOn G E z.proj) (z.proj, w) ha).contMDiffAt
      (((actualDomain G E z.proj).isOpen.preimage continuous_fst).mem_nhds ha)).comp z
        (hb.prodMk (contMDiffAt_const (c := w)))
    have ht := hTI.contMDiffAt.comp z hb
    have hg := hΓ.contMDiffAt.comp z hb
    have hleft := hg.clm_bundle_apply₂ (ht.clm_bundle_apply hframe) contMDiffAt_id
    have hright := ht.clm_bundle_apply (hg.clm_bundle_apply₂ hframe contMDiffAt_id)
    let l : (y : TangentBundle (𝓡 4) (Complement G)) → E.Fiber y.proj := fun y =>
      actualReferenceDifference G E nu ell B hB hnu omega hcompat y.proj
        (ASDAdjoint.FrobeniusEnd.toEnd _ (T y.proj) (actualFrameMap G E z.proj y.proj w)) y.snd
    let r : (y : TangentBundle (𝓡 4) (Complement G)) → E.Fiber y.proj := fun y =>
      ASDAdjoint.FrobeniusEnd.toEnd _ (T y.proj)
        (actualReferenceDifference G E nu ell B hB hnu omega hcompat y.proj
          (actualFrameMap G E z.proj y.proj w) y.snd)
    have hl : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y => (⟨y.proj, l y⟩ : VTotal E)) z := hleft
    have hr : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y => (⟨y.proj, r y⟩ : VTotal E)) z := hright
    have hsub : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y => (⟨y.proj, l y - r y⟩ : VTotal E)) z := by
      rw [contMDiffAt_totalSpace] at hl hr ⊢
      refine ⟨hb, ?_⟩
      let e := trivializationAt SU2Model E.Fiber z.proj
      apply (hl.2.sub hr.2).congr_of_eventuallyEq
      filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber z.proj))] with y hy
      exact (e.linear ℝ hy).map_sub _ _
    apply hsub.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => congrArg
      (fun v : E.Fiber y.proj => (⟨y.proj, v⟩ : VTotal E))
      (actualReferenceEndCorrection_apply G E nu ell B hB hnu omega hcompat y.proj
        (T y.proj) y.snd (actualFrameMap G E z.proj y.proj w))
  apply contMDiffOn_univ.mp
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    (I := 𝓡 4) (F := Frob) (V := EndF E) univ isOpen_univ
    (fun q => actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q (T q))
  simpa only [Set.preimage_univ] using hev.contMDiffOn

private theorem adjointCorrection_smoothSection (T : (q : Complement G) → AdjF E q) :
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
    letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
      NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
    letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
    letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
    letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
    letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
    letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun q => (⟨q, T q⟩ : AdjTotal E)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] Adj)) ∞
      (fun q => (⟨q, actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat q (T q)⟩ :
        TotalSpace (Model 4 →L[ℝ] Adj)
          (fun q : Complement G => TangentSpace (𝓡 4) q →L[ℝ] AdjF E q))) := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
  letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
  letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
  intro hT
  have hTI := (actualAdjointGeometry G E).inclusion_smooth.comp hT
  have hΓ := actualReferenceDifference_contMDiff G E nu ell B hB hnu omega hcompat
  have hev : ContMDiff (𝓡 4).tangent ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
      (fun z : TangentBundle (𝓡 4) (Complement G) =>
        (⟨z.proj, actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat
          z.proj (T z.proj) z.snd⟩ : AdjTotal E)) := by
    intro z
    have hb : ContMDiffAt (𝓡 4).tangent (𝓡 4) ∞
        (fun y : TangentBundle (𝓡 4) (Complement G) => y.proj) z :=
      (Bundle.contMDiff_proj (TangentSpace (𝓡 4) (M := Complement G))).contMDiffAt
    apply adjointFamily_contMDiffAt G E (𝓡 4).tangent
      (fun y : TangentBundle (𝓡 4) (Complement G) => y.proj)
      (fun y => actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat
        y.proj (T y.proj) y.snd) z hb
    intro w
    have ha : z.proj ∈ actualDomain G E z.proj := actualDomain_self G E z.proj
    have hframe := (((actualFrameTotal_contMDiffOn G E z.proj) (z.proj, w) ha).contMDiffAt
      (((actualDomain G E z.proj).isOpen.preimage continuous_fst).mem_nhds ha)).comp z
        (hb.prodMk (contMDiffAt_const (c := w)))
    have ht := hTI.contMDiffAt.comp z hb
    have hg := hΓ.contMDiffAt.comp z hb
    have hleft := hg.clm_bundle_apply₂ (ht.clm_bundle_apply hframe) contMDiffAt_id
    have hright := ht.clm_bundle_apply (hg.clm_bundle_apply₂ hframe contMDiffAt_id)
    let l : (y : TangentBundle (𝓡 4) (Complement G)) → E.Fiber y.proj := fun y =>
      actualReferenceDifference G E nu ell B hB hnu omega hcompat y.proj
        (ASDAdjoint.AdjointFiber.toEnd _ (T y.proj) (actualFrameMap G E z.proj y.proj w)) y.snd
    let r : (y : TangentBundle (𝓡 4) (Complement G)) → E.Fiber y.proj := fun y =>
      ASDAdjoint.AdjointFiber.toEnd _ (T y.proj)
        (actualReferenceDifference G E nu ell B hB hnu omega hcompat y.proj
          (actualFrameMap G E z.proj y.proj w) y.snd)
    have hl : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y => (⟨y.proj, l y⟩ : VTotal E)) z := hleft
    have hr : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y => (⟨y.proj, r y⟩ : VTotal E)) z := hright
    have hsub : ContMDiffAt (𝓡 4).tangent IF ∞
        (fun y => (⟨y.proj, l y - r y⟩ : VTotal E)) z := by
      rw [contMDiffAt_totalSpace] at hl hr ⊢
      refine ⟨hb, ?_⟩
      let e := trivializationAt SU2Model E.Fiber z.proj
      apply (hl.2.sub hr.2).congr_of_eventuallyEq
      filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber z.proj))] with y hy
      exact (e.linear ℝ hy).map_sub _ _
    apply hsub.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun y => congrArg
      (fun v : E.Fiber y.proj => (⟨y.proj, v⟩ : VTotal E))
      (actualReferenceAdjointCorrection_apply G E nu ell B hB hnu omega hcompat y.proj
        (T y.proj) y.snd (actualFrameMap G E z.proj y.proj w))
  apply contMDiffOn_univ.mp
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    (I := 𝓡 4) (F := Adj) (V := AdjF E) univ isOpen_univ
    (fun q => actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat q (T q))
  simpa only [Set.preimage_univ] using hev.contMDiffOn

/-- Actual native derivative on the SAME original End geometry, induced by
the SAME constructed prescribed C. No derivative or regularity assumption. -/
def actualNativeEndConnection :
    ASDWeightedGauge.NativeEndConnection E (actualEndGeometry G E)
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
  letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
  letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
  let D₀ := actualSeedNativeEndConnection G E
  let D := CovariantDerivative.addOneForm D₀.val
    (actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat)
  refine ⟨D, ?_, ?_⟩
  · refine ⟨⟨?_⟩⟩
    intro T hT
    have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
        (fun q => (⟨q, T q⟩ : EndTotal E)) :=
      contMDiffOn_univ.mp (by simpa using hT)
    have hd := contMDiffOn_univ.mp (D₀.property.1.contMDiff.contMDiff hT)
    have ha := endCorrection_smoothSection G E nu ell B hB hnu omega hcompat T hTsm
    exact (hd.add_section ha).contMDiffOn
  · intro T s hT hs q v
    have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Frob)) ∞
        (fun r => (⟨r, T r⟩ : EndTotal E)) := hT
    have hssm : ContMDiff (𝓡 4) IF ∞
        (fun r => (⟨r, s r⟩ : VTotal E)) := hs
    have hTI := (actualEndGeometry G E).inclusion_smooth.comp hTsm
    have hprod := hTI.clm_bundle_apply hssm
    have hd := D₀.property.2 T s hT hs q v
    have hgs := actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat s q
      ((hssm.contMDiffAt (x := q)).mdifferentiableAt (by simp)) v
    have hgt := actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat
      (fun r => ASDAdjoint.FrobeniusEnd.toEnd _ (T r) (s r)) q
      ((hprod.contMDiffAt (x := q)).mdifferentiableAt (by simp)) v
    change ASDAdjoint.FrobeniusEnd.toEnd _ (D₀.val T q v) (s q) +
        ASDAdjoint.FrobeniusEnd.toEnd _
          (actualReferenceEndCorrection G E nu ell B hB hnu omega hcompat q (T q) v) (s q) =
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val
        (fun r => ASDAdjoint.FrobeniusEnd.toEnd _ (T r) (s r)) q v -
      ASDAdjoint.FrobeniusEnd.toEnd _ (T q)
        ((actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val s q v)
    rw [actualReferenceEndCorrection_apply, hd, hgt, hgs, map_sub]
    abel

/-- Actual native derivative on the SAME original Adjoint geometry, induced
by the SAME prescribed C, with the original MINUS commutator for all T,s,q,v. -/
def actualNativeAdjointConnection :
    ASDAdjoint.NativeAdjointConnection E (actualAdjointGeometry G E)
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val := by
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
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  letI : FiberBundle Frob (EndF E) := actualEndFiberBundle G E
  letI : VectorBundle ℝ Frob (EndF E) := actualEndVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Frob (EndF E) (𝓡 4) := actualEndSmoothBundle G E
  letI : FiberBundle Adj (AdjF E) := actualAdjointFiberBundle G E
  letI : VectorBundle ℝ Adj (AdjF E) := actualAdjointVectorBundle G E
  letI : ContMDiffVectorBundle ∞ Adj (AdjF E) (𝓡 4) := actualAdjointSmoothBundle G E
  let D₀ := actualSeedNativeAdjointConnection G E
  let D := CovariantDerivative.addOneForm D₀.val
    (actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat)
  refine ⟨D, ?_, ?_⟩
  · refine ⟨⟨?_⟩⟩
    intro T hT
    have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
        (fun q => (⟨q, T q⟩ : AdjTotal E)) :=
      contMDiffOn_univ.mp (by simpa using hT)
    have hd := contMDiffOn_univ.mp (D₀.property.1.contMDiff.contMDiff hT)
    have ha := adjointCorrection_smoothSection G E nu ell B hB hnu omega hcompat T hTsm
    exact (hd.add_section ha).contMDiffOn
  · intro T s hT hs q v
    have hTsm : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Adj)) ∞
        (fun r => (⟨r, T r⟩ : AdjTotal E)) := hT
    have hssm : ContMDiff (𝓡 4) IF ∞
        (fun r => (⟨r, s r⟩ : VTotal E)) := hs
    have hTI := (actualAdjointGeometry G E).inclusion_smooth.comp hTsm
    have hprod := hTI.clm_bundle_apply hssm
    have hd := D₀.property.2 T s hT hs q v
    have hgs := actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat s q
      ((hssm.contMDiffAt (x := q)).mdifferentiableAt (by simp)) v
    have hgt := actualReferenceDifference_apply G E nu ell B hB hnu omega hcompat
      (fun r => ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r)) q
      ((hprod.contMDiffAt (x := q)).mdifferentiableAt (by simp)) v
    change ASDAdjoint.AdjointFiber.toEnd _ (D₀.val T q v) (s q) +
        ASDAdjoint.AdjointFiber.toEnd _
          (actualReferenceAdjointCorrection G E nu ell B hB hnu omega hcompat q (T q) v) (s q) =
      (actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val
        (fun r => ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r)) q v -
      ASDAdjoint.AdjointFiber.toEnd _ (T q)
        ((actualBoundarySU2Reference G E nu ell B hB hnu omega hcompat).val.val s q v)
    change ASDAdjoint.AdjointFiber.toEnd _ (D₀.val T q v) (s q) =
      actualSeedConnection G E (fun r => ASDAdjoint.AdjointFiber.toEnd _ (T r) (s r)) q v -
        ASDAdjoint.AdjointFiber.toEnd _ (T q) (actualSeedConnection G E s q v) at hd
    rw [actualReferenceAdjointCorrection_apply, hd, hgt, hgs, map_sub]
    abel

end KnotHolonomy.ContractRevision20261027.NativeActualReferenceInducedConnections
end
end ReferenceNativeExactBody04

