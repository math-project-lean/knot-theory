import KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceObstructionStage01Bundle
import KnotHolonomy.ContractRevision20261025Resume.NativeNormalThomCartanOnUnion

/-! E26 canonical reference exact-body qualification stage. Only import headers and anonymous scope boundaries differ. No claim of qualification or adoption before actual native gates. -/

/- BEGIN EXACT BODY 1: KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm -/
section

/-!
The actual local coefficient operator of an original native ambient connection.
The local reference is the already verified derivative in the SAME original
bundle trivialization. Its actual native difference with B defines a tensor;
conjugating that tensor by this original chart gives the potential. The full
first-order local formula is proved from native tensoriality, not assumed.

The original B, original fibers and actual chart/baseSet are retained. This
module supplies no assigned curvature, arbitrary unitary frame, global
trivialization, exterior derivative identity, or characteristic conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeSmoothConnectionGluing
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The unchanged canonical charted-space structure of the original bundle. -/
local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- B minus the actual flat derivative in the original bundle chart. -/
def actualAmbientChartDifference (B : AmbientConnection E) :
    letI := G.ambientCharts
    ∀ x : Ambient d, E.AmbientFiber x →L[ℝ]
      TangentSpace (𝓡 4) x →L[ℝ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (B.isCovariantDerivativeOnUniv.mono (Set.subset_univ e.baseSet)).difference
    (chartConnection_laws (I := 𝓡 4) e)

theorem actualAmbientChartDifference_apply (B : AmbientConnection E)
    (σ : (x : Ambient d) → E.AmbientFiber x) (x : Ambient d) (hx : x ∈ e.baseSet) :
    letI := G.ambientCharts
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model E.AmbientFiber)) x →
    actualAmbientChartDifference G E e B x (σ x) =
      B σ x - chartConnection (I := 𝓡 4) e σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hσ
  exact IsCovariantDerivativeOn.difference_apply
    (B.isCovariantDerivativeOnUniv.mono (Set.subset_univ e.baseSet))
    (chartConnection_laws (I := 𝓡 4) e) hx hσ

/-- A genuine continuous real bilinear potential in the original chart;
first the original fiber coefficient, then the actual tangent direction. -/
def actualAmbientChartPotential (B : AmbientConnection E) (x : Ambient d) :
    letI := G.ambientCharts
    SU2Model →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((e.continuousLinearMapAt ℝ x).postcomp (TangentSpace (𝓡 4) x)).comp
    ((actualAmbientChartDifference G E e B x).comp (e.symmL ℝ x))

theorem actualAmbientChartPotential_apply (B : AmbientConnection E) (x : Ambient d)
    (w : SU2Model) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) x,
      actualAmbientChartPotential G E e B x w v =
        e.continuousLinearMapAt ℝ x
          (actualAmbientChartDifference G E e B x (e.symmL ℝ x w) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rfl

/-- The actual native coefficient equation. Every smoothness condition is
only the usual differentiability needed for the genuine native derivative. -/
theorem actualAmbientConnection_chart_expression (B : AmbientConnection E)
    (σ : (x : Ambient d) → E.AmbientFiber x) (x : Ambient d) (hx : x ∈ e.baseSet) :
    letI := G.ambientCharts
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model E.AmbientFiber)) x →
    ∀ v : TangentSpace (𝓡 4) x,
      e.continuousLinearMapAt ℝ x (B σ x v) =
        mvfderiv (𝓡 4) (chartCoordinates e σ) x v +
          actualAmbientChartPotential G E e B x (chartCoordinates e σ x) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hσ v
  have hD := actualAmbientChartDifference_apply G E e B σ x hx hσ
  have hb : B σ x = chartConnection (I := 𝓡 4) e σ x +
      actualAmbientChartDifference G E e B x (σ x) := by
    rw [hD]
    abel
  rw [hb, ContinuousLinearMap.add_apply, map_add, actualAmbientChartPotential_apply]
  change e.continuousLinearMapAt ℝ x
      (e.symmL ℝ x (mvfderiv (𝓡 4) (chartCoordinates e σ) x v)) +
      e.continuousLinearMapAt ℝ x (actualAmbientChartDifference G E e B x (σ x) v) =
    mvfderiv (𝓡 4) (chartCoordinates e σ) x v +
      e.continuousLinearMapAt ℝ x
        (actualAmbientChartDifference G E e B x
          (e.symmL ℝ x (e.continuousLinearMapAt ℝ x (σ x))) v)
  rw [e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hx]

/-- The constructed chart derivative actually annihilates every constant
section of the ORIGINAL complex frame on its actual baseSet. -/
theorem actualAmbientFlatChart_frame (x : Ambient d) (hx : x ∈ e.baseSet) (w : SU2Model) :
    letI := G.ambientCharts
    chartConnection (I := 𝓡 4) e (fun y => e.symmL ℂ y w) x = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  have hg : chartCoordinates e (fun y => e.symmL ℂ y w) =ᶠ[𝓝 x]
      (fun _ : Ambient d => w) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change e.continuousLinearMapAt ℝ y (e.symmL ℂ y w) = w
    rw [show e.symmL ℂ y w = e.symmL ℝ y w by rw [e.symmL_apply hy, e.symmL_apply hy]]
    exact e.continuousLinearMapAt_symmL hy w
  have hd := actual_mvfderiv_congr hg
  simp only [chartConnection, hd, mvfderiv_const, ContinuousLinearMap.comp_zero]

/-- The potential is literally the native connection evaluated on original
frame sections, in that same frame. No new matrix-valued connection is input. -/
theorem actualAmbientChartPotential_frame (B : AmbientConnection E)
    (x : Ambient d) (hx : x ∈ e.baseSet) (w : SU2Model) :
    letI := G.ambientCharts
    ∀ v : TangentSpace (𝓡 4) x,
      actualAmbientChartPotential G E e B x w v =
        e.continuousLinearMapAt ℝ x (B (fun y => e.symmL ℂ y w) x v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro v
  have hs := ((actualFrameSection_smoothOn E.bundle e w).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [actualAmbientChartPotential_apply]
  rw [show e.symmL ℝ x w = e.symmL ℂ x w by rw [e.symmL_apply hx, e.symmL_apply hx]]
  rw [actualAmbientChartDifference_apply G E e B (fun y => e.symmL ℂ y w) x hx hs,
    actualAmbientFlatChart_frame G E e x hx w, sub_zero]

/-- Exact conversion from the actual coordinate equation back to the original
physical fiber. This is useful for applying the equation twice in curvature. -/
theorem actualAmbientConnection_physical_expression (B : AmbientConnection E)
    (σ : (x : Ambient d) → E.AmbientFiber x) (x : Ambient d) (hx : x ∈ e.baseSet) :
    letI := G.ambientCharts
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model E.AmbientFiber)) x →
    ∀ v : TangentSpace (𝓡 4) x,
      B σ x v = e.symmL ℝ x
        (mvfderiv (𝓡 4) (chartCoordinates e σ) x v +
          actualAmbientChartPotential G E e B x (chartCoordinates e σ x) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hσ v
  have h := congrArg (e.symmL ℝ x)
    (actualAmbientConnection_chart_expression G E e B σ x hx hσ v)
  rw [e.symmL_continuousLinearMapAt hx] at h
  exact h

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
end
end

/- BEGIN EXACT BODY 2: KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity -/
section

/-!
The original determinant-compatibility axiom is localized to the actual given
frame using a genuine smooth bump, then applied to the literal old compact
parallel-frame condition. This supplies the determinant derivative constraint
needed for an old-reference-to-canonical comparison. No constancy is inferred
from a boundary value, and no new compatibility assumption is added to E.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualUnitaryConnectionCompatibility

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
universe u
section ZeroSlots
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable (B : NativeSU2Bundle.{u} M)

theorem actualNativeDeterminant_zero_left (x : M) (v : B.Fiber x) :
    B.determinant x ![0, v] = 0 :=
  (B.determinant x).map_coord_zero (0 : Fin 2) rfl

theorem actualNativeDeterminant_zero_right (x : M) (v : B.Fiber x) :
    B.determinant x ![v, 0] = 0 :=
  (B.determinant x).map_coord_zero (1 : Fin 2) rfl

end ZeroSlots

section NativeFrame
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
variable (B : NativeSU2Bundle.{u} M)
variable (e : Trivialization SU2Model
  (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))

/-- The actual bump-germ construction, now public for subsequent native local
coefficient identities. All values remain in the original physical fibers. -/
theorem actualSmoothSection_globalGerm (U : Set M) (hU : IsOpen U)
    (x : M) (hx : x ∈ U) (s : (y : M) → B.Fiber y)
    (hs : ContMDiffOn (𝓡 4) IF ∞
      (fun y => (TotalSpace.mk' SU2Model y (s y) : TotalSpace SU2Model B.Fiber)) U) :
    ∃ σ : (y : M) → B.Fiber y,
      ContMDiff (𝓡 4) IF ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) ∧
      ∀ᶠ y in 𝓝 x, σ y = s y := by
  have hd : Disjoint Uᶜ ({x} : Set M) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : M → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : M → ℝ) =ᶠ[𝓝 y] (0 : M → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  refine ⟨fun y => b y • s y,
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hbsupp hs, ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

theorem actualFrameSection_globalGerm (x : M) (hx : x ∈ e.baseSet) (v : SU2Model) :
    ∃ σ : (y : M) → B.Fiber y,
      ContMDiff (𝓡 4) IF ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) ∧
      ∀ᶠ y in 𝓝 x, σ y = e.symmL ℂ y v :=
  actualSmoothSection_globalGerm B e.baseSet e.open_baseSet x hx
    (fun y => e.symmL ℂ y v) (actualFrameSection_smoothOn B e v)

theorem actualFrameDeterminant_smoothAt (x : M) (hx : x ∈ e.baseSet) (v w : SU2Model) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞
      (fun y => B.determinant y ![e.symmL ℂ y v, e.symmL ℂ y w]) x := by
  obtain ⟨σ, hσ, hgσ⟩ := actualFrameSection_globalGerm B e x hx v
  obtain ⟨τ, hτ, hgτ⟩ := actualFrameSection_globalGerm B e x hx w
  apply (B.determinant_smooth σ τ hσ hτ).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hgσ, hgτ] with y hyσ hyτ
  rw [hyσ, hyτ]

theorem actualFrameDeterminantDerivative
    (A : CovariantDerivative (𝓡 4) SU2Model B.Fiber)
    (hA : ∀ σ τ : (y : M) → B.Fiber y,
      ContMDiff (𝓡 4) IF ∞
        (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model B.Fiber)) →
      ContMDiff (𝓡 4) IF ∞
        (fun y => (TotalSpace.mk' SU2Model y (τ y) : TotalSpace SU2Model B.Fiber)) →
      ∀ (y : M) (z : TangentSpace (𝓡 4) y),
      mvfderiv (𝓡 4) (fun y => B.determinant y ![σ y, τ y]) y z =
        B.determinant y ![A σ y z, τ y] + B.determinant y ![σ y, A τ y z])
    (x : M) (hx : x ∈ e.baseSet) (v w : SU2Model) (z : TangentSpace (𝓡 4) x) :
    mvfderiv (𝓡 4) (fun y => B.determinant y ![e.symmL ℂ y v, e.symmL ℂ y w]) x z =
      B.determinant x ![A (fun y => e.symmL ℂ y v) x z, e.symmL ℂ x w] +
        B.determinant x ![e.symmL ℂ x v, A (fun y => e.symmL ℂ y w) x z] := by
  obtain ⟨σ, hσ, hgσ⟩ := actualFrameSection_globalGerm B e x hx v
  obtain ⟨τ, hτ, hgτ⟩ := actualFrameSection_globalGerm B e x hx w
  have hσder := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hσ.contMDiffAt.mdifferentiableAt (by simp))
    (((actualFrameSection_smoothOn B e v).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hgσ
  have hτder := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hτ.contMDiffAt.mdifferentiableAt (by simp))
    (((actualFrameSection_smoothOn B e w).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem hgτ
  have hg : (fun y => B.determinant y ![σ y, τ y]) =ᶠ[𝓝 x]
      (fun y => B.determinant y ![e.symmL ℂ y v, e.symmL ℂ y w]) := by
    filter_upwards [hgσ, hgτ] with y hyσ hyτ
    rw [hyσ, hyτ]
  have hh := hA σ τ hσ hτ x z
  rw [actual_mvfderiv_congr hg, hσder, hτder, hgσ.self_of_nhds, hgτ.self_of_nhds] at hh
  exact hh

end NativeFrame

variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

theorem actualAmbientFrameDeterminantDerivative (A : ASDReference.AmbientConnection E)
    (hA : ASDReference.AmbientSU2Condition E A)
    (e : letI := G.ambientCharts;
      Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
    [e.IsLinear ℂ] [MemTrivializationAtlas e]
    (x : Ambient d) (hx : x ∈ e.baseSet) (v w : SU2Model) :
    letI := G.ambientCharts
    ∀ z : TangentSpace (𝓡 4) x,
      mvfderiv (𝓡 4) (fun y => E.bundle.determinant y ![e.symmL ℂ y v, e.symmL ℂ y w]) x z =
        E.bundle.determinant x ![A (fun y => e.symmL ℂ y v) x z, e.symmL ℂ x w] +
          E.bundle.determinant x ![e.symmL ℂ x v, A (fun y => e.symmL ℂ y w) x z] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro z
  exact actualFrameDeterminantDerivative E.bundle e A hA.2.2 x hx v w z

/-- The SAME original reference supplies the determinant derivative-zero input
on both of its actual compact collars. -/
theorem actualAmbientFramedReference_compactDeterminant
    (A : ASDReference.AmbientConnection E) (hA : AmbientFramedReference E A) :
    letI := G.ambientCharts
    ∃ r : ℝ, 0 < r ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ∀ (v w : SU2Model) (z : TangentSpace (𝓡 4) (ambientCore d (globalOuterCollar d p))),
        mvfderiv (𝓡 4)
          (fun y => E.bundle.determinant y ![E.outer.symmL ℂ y v, E.outer.symmL ℂ y w])
          (ambientCore d (globalOuterCollar d p)) z = 0) ∧
      (∀ p : UnitS3 × CollarTime (globalCollarWidth d), p.2.val < r →
        ∀ (v w : SU2Model) (z : TangentSpace (𝓡 4) (ambientCore d (globalInnerCollar d p))),
        mvfderiv (𝓡 4)
          (fun y => E.bundle.determinant y ![E.inner.symmL ℂ y v, E.inner.symmL ℂ y w])
          (ambientCore d (globalInnerCollar d p)) z = 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨hSU, _, r, hr, ho, hi⟩ := hA
  refine ⟨r, hr, ?_, ?_⟩
  · intro p hp v w z
    obtain ⟨hx, hz⟩ := ho p hp
    rw [actualAmbientFrameDeterminantDerivative G E A hSU E.outer _ hx v w z, hz v, hz w]
    simp only [ContinuousLinearMap.zero_apply, actualNativeDeterminant_zero_left,
      actualNativeDeterminant_zero_right, add_zero]
  · intro p hp v w z
    obtain ⟨hx, hz⟩ := hi p hp
    rw [actualAmbientFrameDeterminantDerivative G E A hSU E.inner _ hx v w z, hz v, hz w]
    simp only [ContinuousLinearMap.zero_apply, actualNativeDeterminant_zero_left,
      actualNativeDeterminant_zero_right, add_zero]

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
end
end

/- BEGIN EXACT BODY 3: KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity -/
section

/-!
Actual local regularity of the original native ambient connection coefficients.
The given native global C-infinity law is localized using the actual smooth
section germ. Every local coefficient is then the SAME native connection on
an original frame, evaluated on an actual tangent-bundle frame. The output
is C-infinity on the full genuine overlap of these two original charts.

Neither a local regularity premise nor a coordinate formula is assumed.
Curvature tensoriality, the characteristic scalar's coordinate invariance,
compact integrability and 4D Stokes remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity

section LocalNative
universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (F : NativeSU2Bundle.{u} M)

/-- A genuine local section has a genuine smooth native derivative. The only
connection regularity input is the original global native smoothness law. -/
theorem actualNativeLocalSectionDerivative_smooth
    (A : CovariantDerivative (𝓡 4) SU2Model F.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (U : Set M) (hU : IsOpen U) (σ : (y : M) → F.Fiber y)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun y => (TotalSpace.mk' SU2Model y (σ y) : TotalSpace SU2Model F.Fiber)) U) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model)) ∞
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y (A σ y) :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] F.Fiber y))) U := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  obtain ⟨τ, hτ, hgerm⟩ := actualSmoothSection_globalGerm F U hU x hx σ hσ
  have hAτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model)) ∞
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y (A τ y) :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] F.Fiber y))) :=
    contMDiffOn_univ.mp (hA.contMDiff.contMDiff (by simpa using hτ.contMDiffOn))
  apply hAτ.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hgerm.eventually_nhds, hU.mem_nhds hx] with y hy hyU
  apply congrArg (fun L : TangentSpace (𝓡 4) y →L[ℝ] F.Fiber y =>
    (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y L :
      TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun y => TangentSpace (𝓡 4) y →L[ℝ] F.Fiber y)))
  exact A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hσ.contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp))
    (hτ.contMDiffAt.mdifferentiableAt (by simp)) Filter.univ_mem
    (Filter.Eventually.mono hy (fun _ h => h.symm))

end LocalNative

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The existing canonical Hom-bundle topology, with its model fibers explicit. -/
local instance actualAmbientHomTopology :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Actual smoothness of B on each original complex frame section. -/
theorem actualAmbientOriginalFrameDerivative_smooth
    (B : AmbientConnection E) (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (w : SU2Model) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model)) ∞
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y
        (B (fun z => e.symmL ℂ z w) y) :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y))) e.baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  exact actualNativeLocalSectionDerivative_smooth E.bundle B hB e.baseSet e.open_baseSet
    (fun z => e.symmL ℂ z w) (actualFrameSection_smoothOn E.bundle e w)

variable (τ : letI := G.ambientCharts; letI := G.ambientManifold;
  Trivialization (Model 4)
    (TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d))
variable [hτ : letI := G.ambientCharts; letI := G.ambientManifold;
  MemTrivializationAtlas τ]

/-- Put the already constructed actual coefficient tensor into the actual
tangent-bundle frame. No spatial coordinate map or tangent field is guessed. -/
def actualAmbientCoordinatePotential (B : AmbientConnection E) (x : Ambient d) :
    SU2Model →L[ℝ] Model 4 →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((τ.symmL ℝ x).precomp SU2Model).comp
    (actualAmbientChartPotential G E e B x)

theorem actualAmbientCoordinatePotential_apply (B : AmbientConnection E)
    (x : Ambient d) (w : SU2Model) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualAmbientCoordinatePotential G E e τ B x w v =
      actualAmbientChartPotential G E e B x w (τ.symmL ℝ x v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rfl

private theorem tangentFrame_smoothOn (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (TotalSpace.mk' (Model 4) y (τ.symmL ℝ y v) :
        TangentBundle (𝓡 4) (Ambient d))) τ.baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have h := (τ.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := v)))
    (fun y hy => τ.mem_target.mpr hy)
  apply h.congr
  intro y hy
  rw [τ.symmL_apply hy]
  exact τ.mk_symm hy v

/-- Every coefficient is smooth on the WHOLE actual overlap of the original
bundle chart and original tangent chart, supplied from the native connection. -/
theorem actualAmbientCoordinatePotential_smoothAt
    (B : AmbientConnection E) (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (hxe : x ∈ e.baseSet)
    (hxτ : letI := G.ambientCharts; letI := G.ambientManifold; x ∈ τ.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] Model 4 →L[ℝ] SU2Model) ∞
      (actualAmbientCoordinatePotential G E e τ B) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro v
  have hD := (actualAmbientOriginalFrameDerivative_smooth G E e B hB w).contMDiffAt
    (e.open_baseSet.mem_nhds hxe)
  have hT := (tangentFrame_smoothOn G τ v).contMDiffAt (τ.open_baseSet.mem_nhds hxτ)
  have hDT := hD.clm_bundle_apply hT
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun y => (TotalSpace.mk' SU2Model y
      (B (fun z => e.symmL ℂ z w) y (τ.symmL ℝ y v)) : TotalSpace SU2Model E.AmbientFiber))
    (x₀ := x) (e.mem_source.mpr hxe)).mp hDT).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
  rw [actualAmbientCoordinatePotential_apply, actualAmbientChartPotential_frame G E e B y hy w]
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy _

theorem actualAmbientCoordinatePotential_smoothOn
    (B : AmbientConnection E) (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] Model 4 →L[ℝ] SU2Model) ∞
      (actualAmbientCoordinatePotential G E e τ B) (e.baseSet ∩ τ.baseSet) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  exact (actualAmbientCoordinatePotential_smoothAt G E e τ B hB x hx.1 hx.2).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity
end
end

/- BEGIN EXACT BODY 4: KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential -/
section

/-!
The actual native ambient potential evaluated on actual smooth tangent fields.
Each tangent value has a genuine global smooth extension obtained from the
original local tangent extension and a smooth bump. No global trivialization
or assumed smooth field with the desired value is added.

The directional coefficient is the original local native difference tensor,
and its smoothness follows from the original native connection's smoothness
on actual frame sections. The qualified general native Cartan calculus is
imported unchanged for the next curvature comparison. This module asserts no
characteristic density integrability, transgression, or four-dimensional Stokes.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionForm
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d)

/-- An actual smooth tangent germ is extended by a genuine ambient bump. -/
theorem actualAmbientTangentExtension_exists (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x,
      ∃ X : (y : Ambient d) → TangentSpace (𝓡 4) y,
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X) ∧
          ∀ᶠ y in 𝓝 x, X y = FiberBundle.extend (Model 4) v y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  intro v
  obtain ⟨V, hV, hv⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 4) (Model 4) v
  let U := interior V
  have hU : IsOpen U := isOpen_interior
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr hV
  have hd : Disjoint Uᶜ ({x} : Set (Ambient d)) := by
    apply Set.disjoint_left.mpr
    intro y hy hyx
    exact hy (by simpa only [Set.mem_singleton_iff.mp hyx] using hx)
  obtain ⟨b, hbzero, hbone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := (⊤ : ℕ∞))
  have hbsupp : tsupport (b : Ambient d → ℝ) ⊆ U := by
    intro y hy
    by_contra hout
    have he : (b : Ambient d → ℝ) =ᶠ[𝓝 y] (0 : Ambient d → ℝ) :=
      hbzero.filter_mono (nhds_le_nhdsSet hout)
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hy
  refine ⟨fun y => b y • FiberBundle.extend (Model 4) v y,
    ContMDiffOn.smul_section_of_tsupport b.contMDiff.contMDiffOn hU hbsupp
      (hv.mono interior_subset), ?_⟩
  have hone : ∀ᶠ y in 𝓝 x, b y = 1 :=
    hbone.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))
  filter_upwards [hone] with y hy
  rw [hy, one_smul]

/-- The chosen field is the actual bump extension, not a new input. -/
def actualAmbientGlobalTangentExtension (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) x → (y : Ambient d) → TangentSpace (𝓡 4) y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun v => Classical.choose (actualAmbientTangentExtension_exists G x v)

theorem actualAmbientGlobalTangentExtension_smooth (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% (actualAmbientGlobalTangentExtension G x v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  exact (Classical.choose_spec (actualAmbientTangentExtension_exists G x v)).1

theorem actualAmbientGlobalTangentExtension_germ (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x,
      ∀ᶠ y in 𝓝 x, actualAmbientGlobalTangentExtension G x v y =
        FiberBundle.extend (Model 4) v y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  exact (Classical.choose_spec (actualAmbientTangentExtension_exists G x v)).2

theorem actualAmbientGlobalTangentExtension_at (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x, actualAmbientGlobalTangentExtension G x v x = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [(actualAmbientGlobalTangentExtension_germ G x v).self_of_nhds,
    FiberBundle.extend_apply_self]

variable (E : FramedSU2Bundle.{u} d G)

/-- The same canonical Hom topology used by the actual PASS local regularity supplier. -/
local instance actualAmbientHomTopology :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- The actual potential evaluated on a physical tangent field. -/
def actualAmbientDirectionalPotential (B : AmbientConnection E)
    (X : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (x : Ambient d) : SU2Model →L[ℝ] SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  refine
    { toFun := fun w => actualAmbientChartPotential G E e B x w (X x)
      map_add' := ?_
      map_smul' := ?_
      cont := ?_ }
  · intro v w
    simp only [map_add, ContinuousLinearMap.add_apply]
  · intro a w
    simp only [map_smul, ContinuousLinearMap.smul_apply, RingHom.id_apply]
  · exact (continuous_eval_const (X x)).comp (actualAmbientChartPotential G E e B x).continuous

theorem actualAmbientDirectionalPotential_apply (B : AmbientConnection E)
    (X : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (x : Ambient d) (w : SU2Model) :
    letI := G.ambientCharts
    actualAmbientDirectionalPotential G E e B X x w =
      actualAmbientChartPotential G E e B x w (X x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rfl

/-- Actual smoothness of the native directional endomorphism on its true
original chart. No matrix smoothness is assumed. -/
theorem actualAmbientDirectionalPotential_smoothAt (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (X : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X))
    (x : Ambient d) (hx : x ∈ e.baseSet) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualAmbientDirectionalPotential G E e B X) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  have hD := (actualAmbientOriginalFrameDerivative_smooth G E e B hB w).contMDiffAt
    (e.open_baseSet.mem_nhds hx)
  have hDX := hD.clm_bundle_apply (hX x)
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun y => (TotalSpace.mk' SU2Model y
      (B (fun z => e.symmL ℂ z w) y (X y)) : TotalSpace SU2Model E.AmbientFiber))
    (x₀ := x) (e.mem_source.mpr hx)).mp hDX).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [actualAmbientDirectionalPotential_apply, actualAmbientChartPotential_frame G E e B y hy w]
  exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy _

theorem actualAmbientDirectionalPotential_smoothOn (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (X : letI := G.ambientCharts; (y : Ambient d) → TangentSpace (𝓡 4) y)
    (hX : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (T% X)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (actualAmbientDirectionalPotential G E e B X) e.baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  exact (actualAmbientDirectionalPotential_smoothAt G E e B hB X hX x hx).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientDirectionalPotential
end
end

/- BEGIN EXACT BODY 5: KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent -/
section

/-!
Actual tensoriality in BOTH tangent arguments of the ORIGINAL ambient Cartan
operator. Native smoothness supplies the derivative of each original local
extension as a genuine smooth Hom section. The native Leibniz rules and the
actual manifold Lie-bracket rules then prove TensorialAt, so the existing
Mathlib construction bundles precisely this original operator.

The final input section is the ORIGINAL FiberBundle.extend of an arbitrary
physical fiber value; no smoothness or tensoriality of that output is assumed.
This supplies the real bilinear alternating tangent part of the original
ambientCurvatureMatrix. Fiber tensoriality, scalar coordinate invariance,
KIntegrable, transgression and four-dimensional Stokes remain separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientLocalConnectionRegularity

namespace KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent

universe u
variable {K : Representative} {d : ImmersedDisk K}
variable (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The same given ambient structures and canonical Hom topology. -/
local instance actualAmbientHomTopology :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun y : Ambient d => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (Model 4) (TangentSpace (𝓡 4) (M := Ambient d)) SU2Model E.AmbientFiber

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- The unchanged Cartan order is antisymmetric before any tensor packaging. -/
theorem actualAmbientCurvatureAction_swap (B : AmbientConnection E)
    (σ : (y : Ambient d) → E.AmbientFiber y) (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ X Y : (y : Ambient d) → TangentSpace (𝓡 4) y,
      ambientCurvatureAction E B X Y σ x = -ambientCurvatureAction E B Y X σ x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y
  rw [ambientCurvatureAction, ambientCurvatureAction,
    VectorField.mlieBracket_swap (V := Y) (W := X)]
  simp only [Pi.neg_apply, map_neg]
  abel

private theorem curvature_tensorial_left (B : AmbientConnection E)
    (σ : (y : Ambient d) → E.AmbientFiber y) (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model))
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y (B σ y) :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y))) x →
    ∀ Y : (y : Ambient d) → TangentSpace (𝓡 4) y,
      TensorialAt (𝓡 4) (Model 4) (fun X => ambientCurvatureAction E B X Y σ x) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hD Y
  constructor
  · intro f X hf hX
    have hsec : (fun y => B σ y (f y • X y)) =
        f • (fun y => B σ y (X y)) := by
      funext y
      exact (B σ y).map_smul (f y) (X y)
    simp only [ambientCurvatureAction, Pi.smul_apply']
    rw [hsec, B.isCovariantDerivativeOnUniv.leibniz (hD.clm_bundle_apply hX) hf,
      VectorField.mlieBracket_smul_left hf hX]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, map_neg, neg_smul, smul_sub]
    module
  · intro X X' hX hX'
    have hsec : (fun y => B σ y (X y + X' y)) =
        (fun y => B σ y (X y)) + (fun y => B σ y (X' y)) := by
      funext y
      exact (B σ y).map_add (X y) (X' y)
    simp only [ambientCurvatureAction, Pi.add_apply]
    rw [hsec, B.isCovariantDerivativeOnUniv.add
      (hD.clm_bundle_apply hX) (hD.clm_bundle_apply hX'),
      VectorField.mlieBracket_add_left hX hX']
    simp only [ContinuousLinearMap.add_apply, map_add]
    abel

private theorem curvature_tensorial_right (B : AmbientConnection E)
    (σ : (y : Ambient d) → E.AmbientFiber y) (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model))
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y (B σ y) :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y))) x →
    ∀ X : (y : Ambient d) → TangentSpace (𝓡 4) y,
      TensorialAt (𝓡 4) (Model 4) (fun Y => ambientCurvatureAction E B X Y σ x) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hD X
  have hL := curvature_tensorial_left G E B σ x hD X
  constructor
  · intro f Y hf hY
    calc
      ambientCurvatureAction E B X (f • Y) σ x =
          -ambientCurvatureAction E B (f • Y) X σ x :=
        actualAmbientCurvatureAction_swap G E B σ x X (f • Y)
      _ = -(f x • ambientCurvatureAction E B Y X σ x) := by rw [hL.smul hf hY]
      _ = f x • ambientCurvatureAction E B X Y σ x := by
        rw [actualAmbientCurvatureAction_swap G E B σ x Y X]
        simp
  · intro Y Y' hY hY'
    calc
      ambientCurvatureAction E B X (Y + Y') σ x =
          -ambientCurvatureAction E B (Y + Y') X σ x :=
        actualAmbientCurvatureAction_swap G E B σ x X (Y + Y')
      _ = -(ambientCurvatureAction E B Y X σ x +
          ambientCurvatureAction E B Y' X σ x) := by rw [hL.add hY hY']
      _ = ambientCurvatureAction E B X Y σ x + ambientCurvatureAction E B X Y' σ x := by
        rw [actualAmbientCurvatureAction_swap G E B σ x Y X,
          actualAmbientCurvatureAction_swap G E B σ x Y' X]
        abel

/-- The needed Hom regularity for the ORIGINAL extension is supplied by
actual native smoothness and its genuine open neighborhood of extension. -/
theorem actualAmbientOriginalExtensionDerivative_mdifferentiableAt
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (s : E.AmbientFiber x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Model 4 →L[ℝ] SU2Model))
      (fun y => (TotalSpace.mk' (Model 4 →L[ℝ] SU2Model) y
        (B (FiberBundle.extend SU2Model s) y) :
        TotalSpace (Model 4 →L[ℝ] SU2Model)
          (fun y => TangentSpace (𝓡 4) y →L[ℝ] E.AmbientFiber y))) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 4) SU2Model s
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  have h := actualNativeLocalSectionDerivative_smooth E.bundle B hB (interior U)
    isOpen_interior (FiberBundle.extend SU2Model s) (hs.mono interior_subset)
  exact (h.contMDiffAt (isOpen_interior.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The bilinear map is built from the ORIGINAL Cartan action itself, not
from an independently assigned formula. -/
def actualAmbientCurvatureTangentTensor (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (s : E.AmbientFiber x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] E.AmbientFiber x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let σ := FiberBundle.extend SU2Model s
  have hD := actualAmbientOriginalExtensionDerivative_mdifferentiableAt G E B hB x s
  exact TensorialAt.mkHom₂ (fun X Y => ambientCurvatureAction E B X Y σ x) x
    (fun Y _ => curvature_tensorial_left G E B σ x hD Y)
    (fun X _ => curvature_tensorial_right G E B σ x hD X)

/-- In the defining original extensions this is exactly the original action. -/
theorem actualAmbientCurvatureTangentTensor_apply (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (s : E.AmbientFiber x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v w : TangentSpace (𝓡 4) x,
      actualAmbientCurvatureTangentTensor G E B hB x s v w =
        ambientCurvatureAction E B (FiberBundle.extend (Model 4) v)
          (FiberBundle.extend (Model 4) w) (FiberBundle.extend SU2Model s) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v w
  rfl

/-- Any actual differentiable vector fields with the same point values give
the very same native curvature; no global frame or extension is assumed. -/
theorem actualAmbientCurvatureTangentTensor_on_fields (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (s : E.AmbientFiber x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (X Y : (y : Ambient d) → TangentSpace (𝓡 4) y),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun y => (TotalSpace.mk' (Model 4) y (X y) : TangentBundle (𝓡 4) (Ambient d))) x →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun y => (TotalSpace.mk' (Model 4) y (Y y) : TangentBundle (𝓡 4) (Ambient d))) x →
      actualAmbientCurvatureTangentTensor G E B hB x s (X x) (Y x) =
        ambientCurvatureAction E B X Y (FiberBundle.extend SU2Model s) x := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro X Y hX hY
  apply TensorialAt.mkHom₂_apply _ _ hX hY

/-- Alternation is that of the actual native Cartan expression. -/
theorem actualAmbientCurvatureTangentTensor_self (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (s : E.AmbientFiber x) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x, actualAmbientCurvatureTangentTensor G E B hB x s v v = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  rw [actualAmbientCurvatureTangentTensor_apply]
  simp [ambientCurvatureAction, VectorField.mlieBracket_self]

/-- The original characteristic matrix entries are evaluations of the same
proved real bilinear tangent tensor in the original characteristic basis. -/
theorem actualAmbientCurvatureMatrix_tangentExpression (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (v w : TangentSpace (𝓡 4) x) (i j : Fin 2),
      ambientCurvatureMatrix E B x v w i j = ambientFiberCoordinates E x
        (actualAmbientCurvatureTangentTensor G E B hB x
          ((ambientFiberCoordinates E x).symm (EuclideanSpace.basisFun (Fin 2) ℂ j)) v w) i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v w i j
  rfl

theorem actualAmbientCurvatureMatrix_self (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold; CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ v : TangentSpace (𝓡 4) x, ambientCurvatureMatrix E B x v v = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v
  ext i j
  rw [actualAmbientCurvatureMatrix_tangentExpression G E B hB x,
    actualAmbientCurvatureTangentTensor_self G E B hB x]
  simp

end KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTangent
end
end
