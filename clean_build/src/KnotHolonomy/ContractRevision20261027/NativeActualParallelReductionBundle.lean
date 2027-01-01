import KnotHolonomy.ContractRevision20261027.NativeActualAmbientSU2SeedBundle

/-! Actual smooth SU(2) ambient connection and original ParallelReduction
on the same arbitrary E and the same B-dependent neighborhood.
Whole original closed ends retain the actual relative-section flat derivative.
Prescribed EndReference and joint Raw remain separate duties. -/


/- Exact frozen SOURCE-passed body: section_flat001. -/
section

/-! The literal flat connection of any supplied genuine smooth nonzero section,
on its actual open nonzero domain. This isolates the section parameter needed
for the original relative section; it does not assume a connection or reduction
law. The following actual construction will instantiate every field from G/E/B.
All norms, determinants and real tangent derivatives are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualSectionUnitaryFrame NativeActualSectionUnitaryFrameRegularity
open KnotHolonomy.ContractRevision20261027
open NativeActualUnitaryConnectionCompatibility

namespace KnotHolonomy.ContractRevision20261027.NativeSmoothUnitarySectionConnection
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M)

structure Data where
  sectionValue : (y : M) → B.Fiber y
  section_smooth : ContMDiff (𝓡 4) IF ∞
    (fun y => (⟨y, sectionValue y⟩ : TotalSpace SU2Model B.Fiber))
  domain : TopologicalSpace.Opens M
  nonzero : ∀ q : domain, sectionValue q.val ≠ 0

variable (S : Data B)

def coordinates (q : S.domain) : B.Fiber q.val ≃ₗᵢ[ℂ] SU2Model :=
  actualNativeUnitCoordinates B q.val
    (actualNativeSectionWeight B (S.sectionValue) (S.domain) q • S.sectionValue q.val)
    (actualNativeSectionWeight_norm B (S.sectionValue) (S.domain)
      (S.nonzero) q)

def frame (q : S.domain) : SU2Model ≃ₗᵢ[ℂ] B.Fiber q.val :=
  (coordinates B S q).symm

theorem frame_inner (q : S.domain) (v w : SU2Model) :
    inner ℂ (frame B S q v) (frame B S q w) = inner ℂ v w :=
  (frame B S q).inner_map_map v w

theorem frame_determinant (q : S.domain) (v w : SU2Model) :
    B.determinant q.val ![frame B S q v, frame B S q w] =
      v 0 * w 1 - v 1 * w 0 :=
  actualNativeUnitFrame_determinant B q.val _ _ v w

/-- Totalized coefficient map; only interior-domain values are differentiated. -/
def coordinateMap (y : M) : B.Fiber y →L[ℂ] SU2Model := by
  classical
  exact if hy : y ∈ S.domain then
    (coordinates B S ⟨y, hy⟩).toContinuousLinearEquiv.toContinuousLinearMap else 0

def frameMap (y : M) : SU2Model →L[ℂ] B.Fiber y := by
  classical
  exact if hy : y ∈ S.domain then
    (frame B S ⟨y, hy⟩).toContinuousLinearEquiv.toContinuousLinearMap else 0

theorem frameMap_coordinateMap (y : M) (hy : y ∈ S.domain) (v : B.Fiber y) :
    frameMap B S y (coordinateMap B S y v) = v := by
  simp only [frameMap, coordinateMap, dif_pos hy]
  exact (coordinates B S ⟨y, hy⟩).symm_apply_apply v

theorem coordinateMap_frameMap (y : M) (hy : y ∈ S.domain) (v : SU2Model) :
    coordinateMap B S y (frameMap B S y v) = v := by
  simp only [frameMap, coordinateMap, dif_pos hy]
  exact (coordinates B S ⟨y, hy⟩).apply_symm_apply v

def coefficientSection (σ : (y : M) → B.Fiber y) (y : M) : SU2Model :=
  coordinateMap B S y (σ y)

section Matrix
variable
  (e : Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model B.Fiber → M))
  [MemTrivializationAtlas e]

/-- Coefficients in an actual original atlas chart, restricted to real scalars. -/
def matrix (y : M) : SU2Model →L[ℝ] SU2Model :=
  ((coordinateMap B S y).comp (e.symmL ℂ y)).restrictScalars ℝ

theorem matrix_on_domain (q : S.domain) :
    matrix B S e q.val = actualNativeSectionMatrix B (S.sectionValue) (S.domain) e q := by
  apply ContinuousLinearMap.ext
  intro v
  change coordinateMap B S q.val (e.symmL ℂ q.val v) =
    actualNativeDeterminantCoordinates B q.val
      (actualNativeSectionWeight B (S.sectionValue) (S.domain) q • S.sectionValue q.val)
      (e.symmL ℂ q.val v)
  rw [coordinateMap, dif_pos q.property]
  rfl

theorem matrix_contMDiffAt {y : M} (hy : y ∈ S.domain) (he : y ∈ e.baseSet) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ (matrix B S e) y := by
  apply (contMDiffAt_subtype_iff (U := S.domain) (x := ⟨y, hy⟩)).mp
  have h := actualNativeSectionMatrix_contMDiffAt B (S.sectionValue)
    (S.section_smooth) (S.domain) (S.nonzero) e ⟨y, hy⟩ he
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (matrix_on_domain B S e)

theorem coefficientSection_eq_matrix (σ : (y : M) → B.Fiber y) {y : M}
    (he : y ∈ e.baseSet) :
    coefficientSection B S σ y = matrix B S e y (e (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)).2 := by
  change coordinateMap B S y (σ y) =
    coordinateMap B S y (e.symmL ℂ y (e (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)).2)
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e he (σ y),
    e.symmL_continuousLinearMapAt he (σ y)]

end Matrix

theorem coefficientSection_mdifferentiableAt (σ : (y : M) → B.Fiber y)
    {y : M} (hy : y ∈ S.domain)
    (hσ : MDifferentiableAt (𝓡 4) IF
      (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (coefficientSection B S σ) y := by
  let e := trivializationAt SU2Model B.Fiber y
  have he : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc := (e.mdifferentiableAt_section_iff (𝓡 4) σ he).mp hσ
  have hA := (matrix_contMDiffAt B S e hy he).mdifferentiableAt (by simp)
  apply (hA.clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with z hz
  exact coefficientSection_eq_matrix B S e σ hz

theorem coefficientSection_contMDiffOn (σ : (y : M) → B.Fiber y)
    (hσ : ContMDiffOn (𝓡 4) IF ∞
      (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) (S.domain)) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (coefficientSection B S σ) (S.domain) := by
  intro y hy
  let e := trivializationAt SU2Model B.Fiber y
  have he : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hσat := (hσ y hy).contMDiffAt ((S.domain).isOpen.mem_nhds hy)
  have hc := ((e.contMDiffAt_iff (IM := 𝓡 4) (IB := 𝓡 4) (n := ∞)
    (f := fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := y) (e.mem_source.mpr he)).mp hσat).2
  apply ContMDiffAt.contMDiffWithinAt
  apply ((matrix_contMDiffAt B S e hy he).clm_apply hc).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he] with z hz
  exact coefficientSection_eq_matrix B S e σ hz

/-- The literal flat derivative in the actual locally constructed unitary frame. -/
def localConnection (σ : (y : M) → B.Fiber y) (y : M) :
    TangentSpace (𝓡 4) y →L[ℝ] B.Fiber y :=
  ((frameMap B S y).restrictScalars ℝ).comp (mvfderiv (𝓡 4) (coefficientSection B S σ) y)

theorem localConnection_laws :
    IsCovariantDerivativeOn SU2Model (localConnection B S) (S.domain) where
  add := by
    intro σ τ y hσ hτ hy
    have heq : coefficientSection B S (σ + τ) =
        coefficientSection B S σ + coefficientSection B S τ := by
      funext z
      exact map_add (coordinateMap B S z) (σ z) (τ z)
    simp only [localConnection, heq,
      mvfderiv_add (coefficientSection_mdifferentiableAt B S σ hy hσ)
        (coefficientSection_mdifferentiableAt B S τ hy hτ), ContinuousLinearMap.comp_add]
  leibniz := by
    intro σ g y hσ hg hy
    have heq : coefficientSection B S (g • σ) = g • coefficientSection B S σ := by
      funext z
      exact map_smul ((coordinateMap B S z).restrictScalars ℝ) (g z) (σ z)
    simp only [localConnection, heq,
      mvfderiv_smul hg (coefficientSection_mdifferentiableAt B S σ hy hσ)]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul]
    change g y • frameMap B S y (mvfderiv (𝓡 4) (coefficientSection B S σ) y v) +
        (mvfderiv (𝓡 4) g y v) • frameMap B S y (coefficientSection B S σ y) =
      g y • frameMap B S y (mvfderiv (𝓡 4) (coefficientSection B S σ) y v) +
        (mvfderiv (𝓡 4) g y v) • σ y
    rw [show frameMap B S y (coefficientSection B S σ y) = σ y from
      frameMap_coordinateMap B S y hy (σ y)]

theorem frameTotal_contMDiffOn :
    ContMDiffOn IF IF ∞
      (fun z : M × SU2Model => (⟨z.1, frameMap B S z.1 z.2⟩ : TotalSpace SU2Model B.Fiber))
      (Prod.fst ⁻¹' (S.domain : Set M)) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  let e := trivializationAt SU2Model B.Fiber z.1
  have he : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hC := matrix_contMDiffAt B S e hz he
  have hinvert : (matrix B S e z.1).IsInvertible := by
    rw [matrix_on_domain B S e ⟨z.1, hz⟩]
    exact actualNativeSectionMatrix_isInvertible B (S.sectionValue) (S.domain)
      (S.nonzero) e ⟨z.1, hz⟩ he
  have hi := hinvert.contDiffAt_map_inverse.contMDiffAt.comp z.1 hC
  have hcoord := (hi.comp z
    (contMDiffAt_fst : ContMDiffAt IF (𝓡 4) ∞ (Prod.fst : M × SU2Model → M) z)).clm_apply
      (contMDiffAt_snd : ContMDiffAt IF 𝓘(ℝ, SU2Model) ∞ (Prod.snd : M × SU2Model → SU2Model) z)
  apply (e.contMDiffAt_iff (IM := IF) (IB := 𝓡 4) (n := ∞)
    (f := fun r : M × SU2Model =>
      (⟨r.1, frameMap B S r.1 r.2⟩ : TotalSpace SU2Model B.Fiber))
    (x₀ := z) (e.mem_source.mpr he)).mpr
  refine ⟨contMDiffAt_fst, ?_⟩
  apply hcoord.congr_of_eventuallyEq
  have hU : ∀ᶠ r : M × SU2Model in 𝓝 z, r.1 ∈ S.domain :=
    ((S.domain).isOpen.preimage continuous_fst).mem_nhds hz
  have hE : ∀ᶠ r : M × SU2Model in 𝓝 z, r.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage continuous_fst).mem_nhds he
  filter_upwards [hU, hE] with r hrU hrE
  change (e (⟨r.1, frameMap B S r.1 r.2⟩ : TotalSpace SU2Model B.Fiber)).2 =
    (matrix B S e r.1).inverse r.2
  rw [matrix_on_domain B S e ⟨r.1, hrU⟩]
  simp only [frameMap, dif_pos hrU]
  exact (actualNativeSectionMatrix_inverse_apply B (S.sectionValue) (S.domain)
    (S.nonzero) e ⟨r.1, hrU⟩ hrE r.2).symm

theorem localConnection_smooth :
    ContMDiffCovariantDerivativeOn SU2Model ∞ (localConnection B S) (S.domain) := by
  refine ⟨?_⟩
  intro σ hσ
  have hc := coefficientSection_contMDiffOn B S σ (by simpa using hσ)
  have hd := KnotHolonomy.Dots.Development.FlatCorrespondence.native_mvfderiv_evaluation_contMDiffOn
    (𝓡 4) (S.domain) (S.domain).isOpen (coefficientSection B S σ) hc
  have hp : ContMDiff (𝓡 4).tangent (𝓡 4) ∞
      (fun z : TangentBundle (𝓡 4) M => z.proj) := Bundle.contMDiff_proj (TangentSpace (𝓡 4))
  have hs := (frameTotal_contMDiffOn B S).comp (hp.contMDiffOn.prodMk hd)
    (fun z hz => hz)
  apply NativeSmoothConnectionGluing.homSection_contMDiffOn_of_evaluation
    (S.domain) (S.domain).isOpen (localConnection B S σ)
  exact hs
theorem coordinateMap_inner (y : M) (hy : y ∈ S.domain) (v w : B.Fiber y) :
    inner ℂ (coordinateMap B S y v) (coordinateMap B S y w) = inner ℂ v w := by
  simp only [coordinateMap, dif_pos hy]
  exact (coordinates B S ⟨y, hy⟩).inner_map_map v w

theorem coordinateMap_determinant (y : M) (hy : y ∈ S.domain) (v w : B.Fiber y) :
    modelDeterminant (coordinateMap B S y v) (coordinateMap B S y w) =
      B.determinant y ![v, w] := by
  have h := frame_determinant B S ⟨y, hy⟩
    (coordinates B S ⟨y, hy⟩ v) (coordinates B S ⟨y, hy⟩ w)
  rw [modelDeterminant_apply]
  simp only [coordinateMap, dif_pos hy]
  change (coordinates B S ⟨y, hy⟩ v) 0 * (coordinates B S ⟨y, hy⟩ w) 1 -
    (coordinates B S ⟨y, hy⟩ v) 1 * (coordinates B S ⟨y, hy⟩ w) 0 = _
  simpa only [frame, LinearIsometryEquiv.symm_apply_apply] using h.symm

theorem coordinateMap_localConnection (y : M) (hy : y ∈ S.domain)
    (σ : (z : M) → B.Fiber z) (v : TangentSpace (𝓡 4) y) :
    coordinateMap B S y (localConnection B S σ y v) =
      mvfderiv (𝓡 4) (coefficientSection B S σ) y v := by
  exact coordinateMap_frameMap B S y hy _

theorem localConnection_complexLeibniz (y : M) (hy : y ∈ S.domain)
    (f : M → ℂ) (σ : (z : M) → B.Fiber z)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f y)
    (hσ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (v : TangentSpace (𝓡 4) y) :
    localConnection B S (fun z => f z • σ z) y v =
      f y • localConnection B S σ y v + (mvfderiv (𝓡 4) f y v) • σ y := by
  have heq : coefficientSection B S (fun z => f z • σ z) =
      fun z => f z • coefficientSection B S σ z := by
    funext z
    exact map_smul (coordinateMap B S z) (f z) (σ z)
  have hd := actual_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    f (coefficientSection B S σ) y hf
    (coefficientSection_mdifferentiableAt B S σ hy hσ) v
  simp only [ContinuousLinearMap.lsmul_apply] at hd
  change frameMap B S y (mvfderiv (𝓡 4) (coefficientSection B S (fun z => f z • σ z)) y v) = _
  rw [heq, hd, map_add, map_smul, map_smul]
  rw [show frameMap B S y (coefficientSection B S σ y) = σ y from
    frameMap_coordinateMap B S y hy (σ y)]
  rfl

theorem localConnection_hermitian (y : M) (hy : y ∈ S.domain)
    (σ τ : (z : M) → B.Fiber z)
    (hσ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (hτ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, τ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v =
      inner ℂ (localConnection B S σ y v) (τ y) + inner ℂ (σ y) (localConnection B S τ y v) := by
  have heq : (fun z => inner ℂ (σ z) (τ z)) =ᶠ[𝓝 y]
      (fun z => modelHermitian (coefficientSection B S σ z) (coefficientSection B S τ z)) := by
    filter_upwards [(S.domain).isOpen.mem_nhds hy] with z hz
    exact ((modelHermitian_apply _ _).trans (coordinateMap_inner B S z hz (σ z) (τ z))).symm
  rw [actual_mvfderiv_congr heq]
  have hd := actual_mvfderiv_bilinear modelHermitian
    (coefficientSection B S σ) (coefficientSection B S τ) y
    (coefficientSection_mdifferentiableAt B S σ hy hσ)
    (coefficientSection_mdifferentiableAt B S τ hy hτ) v
  rw [hd]
  rw [← coordinateMap_inner B S y hy (localConnection B S σ y v) (τ y),
    ← coordinateMap_inner B S y hy (σ y) (localConnection B S τ y v),
    coordinateMap_localConnection B S y hy σ v, coordinateMap_localConnection B S y hy τ v]
  simp only [modelHermitian_apply, coefficientSection]
  exact add_comm _ _

theorem localConnection_determinant (y : M) (hy : y ∈ S.domain)
    (σ τ : (z : M) → B.Fiber z)
    (hσ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (hτ : MDifferentiableAt (𝓡 4) IF (fun z => (⟨z, τ z⟩ : TotalSpace SU2Model B.Fiber)) y)
    (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v =
      B.determinant y ![localConnection B S σ y v, τ y] +
        B.determinant y ![σ y, localConnection B S τ y v] := by
  have heq : (fun z => B.determinant z ![σ z, τ z]) =ᶠ[𝓝 y]
      (fun z => modelDeterminant (coefficientSection B S σ z) (coefficientSection B S τ z)) := by
    filter_upwards [(S.domain).isOpen.mem_nhds hy] with z hz
    exact (coordinateMap_determinant B S z hz (σ z) (τ z)).symm
  rw [actual_mvfderiv_congr heq]
  rw [actual_mvfderiv_bilinear modelDeterminant
    (coefficientSection B S σ) (coefficientSection B S τ) y
    (coefficientSection_mdifferentiableAt B S σ hy hσ)
    (coefficientSection_mdifferentiableAt B S τ hy hτ) v]
  rw [← coordinateMap_determinant B S y hy (localConnection B S σ y v) (τ y),
    ← coordinateMap_determinant B S y hy (σ y) (localConnection B S τ y v),
    coordinateMap_localConnection B S y hy σ v, coordinateMap_localConnection B S y hy τ v]
  exact add_comm _ _

end KnotHolonomy.ContractRevision20261027.NativeSmoothUnitarySectionConnection

end -- original noncomputable section
end -- isolated source body

/- Exact frozen SOURCE-passed body: protected001. -/
section

/-! Actual protected connection: the closed set C is inside the supplied
nonzero section domain. A genuinely constructed two-set smooth partition
uses that section's flat derivative near C and the already constructed ambient
SU(2) seed elsewhere. No connection law or parallelism is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ContractRevision20261027

namespace KnotHolonomy.ContractRevision20261027.NativeActualProtectedSU2Connection
universe u
local notation "IF" => (ModelWithCorners.prod (𝓡 4) 𝓘(ℝ, SU2Model))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]
  (B : NativeSU2Bundle.{u} M) (S : NativeSmoothUnitarySectionConnection.Data B)
open NativeSmoothUnitarySectionConnection

/-- The second partition term has closed support outside C. -/
def smallerDomains (C : Set M) : Bool → Set M
  | true => S.domain
  | false => Cᶜ

def partitionData (C : Set M) (hC : IsClosed C) (hCU : C ⊆ S.domain) :
    {ρ : SmoothPartitionOfUnity Bool (𝓡 4) M // ρ.IsSubordinate (smallerDomains B S C)} := by
  have hopen (i : Bool) : IsOpen (smallerDomains B S C i) := by
    cases i
    · exact hC.isOpen_compl
    · exact S.domain.isOpen
  have hcover : (univ : Set M) ⊆ ⋃ i, smallerDomains B S C i := by
    intro y hy
    by_cases h : y ∈ C
    · exact mem_iUnion.mpr ⟨true, hCU h⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  have h := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ
    (smallerDomains B S C) hopen hcover
  exact ⟨h.choose, h.choose_spec⟩

/-- The seed is smooth on all M, while the first connection is local. -/
def largerDomains : Bool → Set M
  | true => S.domain
  | false => univ

def localConnections : Bool → ((y : M) → B.Fiber y) →
    ((y : M) → TangentSpace (𝓡 4) y →L[ℝ] B.Fiber y)
  | true => localConnection B S
  | false => NativeActualUnitaryLocalConnection.globalConnection B

theorem localConnections_laws (i : Bool) :
    IsCovariantDerivativeOn SU2Model (localConnections B S i) (largerDomains B S i) := by
  cases i
  · exact (NativeActualUnitaryLocalConnection.globalConnection B).isCovariantDerivativeOnUniv
  · exact localConnection_laws B S

theorem localConnections_smooth (i : Bool) :
    ContMDiffCovariantDerivativeOn SU2Model ∞ (localConnections B S i) (largerDomains B S i) := by
  cases i
  · exact (NativeActualUnitaryLocalConnection.globalConnection_smooth B).contMDiff
  · exact localConnection_smooth B S

theorem partitionData_subordinate (C : Set M) (hC : IsClosed C) (hCU : C ⊆ S.domain) :
    (partitionData B S C hC hCU).val.IsSubordinate (largerDomains B S) := by
  intro i y hy
  have h := (partitionData B S C hC hCU).property i hy
  cases i
  · exact mem_univ y
  · exact h

def connection (C : Set M) (hC : IsClosed C) (hCU : C ⊆ S.domain) :
    CovariantDerivative (𝓡 4) SU2Model B.Fiber :=
  NativeSmoothConnectionGluing.connection (partitionData B S C hC hCU).val
    (largerDomains B S) (partitionData_subordinate B S C hC hCU)
    (localConnections B S) (localConnections_laws B S)

theorem connection_smooth (C : Set M) (hC : IsClosed C) (hCU : C ⊆ S.domain) :
    CovariantDerivative.ContMDiffCovariantDerivative (connection B S C hC hCU) ∞ := by
  apply NativeSmoothConnectionGluing.connection_smooth
  · intro i
    cases i
    · exact isOpen_univ
    · exact S.domain.isOpen
  · exact localConnections_smooth B S

/-- Pointwise equality holds even for nonsmooth totalized sections; this matters
for the original projectedSection, which is only differentiated in the interior. -/
theorem connection_eq_flat (C : Set M) (hC : IsClosed C) (hCU : C ⊆ S.domain)
    (σ : (y : M) → B.Fiber y) (y : M) (hy : y ∈ C) :
    connection B S C hC hCU σ y = localConnection B S σ y := by
  change (∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
    (partitionData B S C hC hCU).val i y • localConnections B S i σ y) = _
  calc
    _ = ∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
        (partitionData B S C hC hCU).val i y • localConnection B S σ y := by
      apply Finset.sum_congr rfl
      intro i hi
      cases i
      · have hout := (partitionData B S C hC hCU).property false
          (subset_closure (((partitionData B S C hC hCU).val.mem_finsupport y).mp hi))
        exact False.elim (hout hy)
      · rfl
    _ = (∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
        (partitionData B S C hC hCU).val i y) • localConnection B S σ y := by
      rw [Finset.sum_smul]
    _ = _ := by rw [(partitionData B S C hC hCU).val.sum_finsupport y (mem_univ y), one_smul]

open NativeActualAmbientSU2Connection

theorem localConnections_complexLeibniz (i : Bool) (y : M) (hy : y ∈ largerDomains B S i)
    (f : M → ℂ) (σ : (z : M) → B.Fiber z)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)))
    (v : TangentSpace (𝓡 4) y) :
    localConnections B S i (fun z => f z • σ z) y v =
      f y • localConnections B S i σ y v + (mvfderiv (𝓡 4) f y v) • σ y := by
  cases i
  · exact globalConnection_complexLeibniz B f σ hf hσ y v
  · exact localConnection_complexLeibniz B S y hy f σ
      (hf.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp)) v

theorem localConnections_hermitian (i : Bool) (y : M) (hy : y ∈ largerDomains B S i)
    (σ τ : (z : M) → B.Fiber z)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)))
    (hτ : ContMDiff (𝓡 4) IF ∞ (fun z => (⟨z, τ z⟩ : TotalSpace SU2Model B.Fiber)))
    (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v =
      inner ℂ (localConnections B S i σ y v) (τ y) +
        inner ℂ (σ y) (localConnections B S i τ y v) := by
  cases i
  · exact globalConnection_hermitian B σ τ hσ hτ y v
  · exact localConnection_hermitian B S y hy σ τ
      (hσ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) v

theorem localConnections_determinant (i : Bool) (y : M) (hy : y ∈ largerDomains B S i)
    (σ τ : (z : M) → B.Fiber z)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun z => (⟨z, σ z⟩ : TotalSpace SU2Model B.Fiber)))
    (hτ : ContMDiff (𝓡 4) IF ∞ (fun z => (⟨z, τ z⟩ : TotalSpace SU2Model B.Fiber)))
    (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v =
      B.determinant y ![localConnections B S i σ y v, τ y] +
        B.determinant y ![σ y, localConnections B S i τ y v] := by
  cases i
  · exact globalConnection_determinant B σ τ hσ hτ y v
  · exact localConnection_determinant B S y hy σ τ
      (hσ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp)) v

variable (C : Set M) (hC : IsClosed C) (hCU : C ⊆ S.domain)

theorem connection_apply (σ : (y : M) → B.Fiber y) (y : M)
    (v : TangentSpace (𝓡 4) y) :
    connection B S C hC hCU σ y v = ∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
      (partitionData B S C hC hCU).val i y • localConnections B S i σ y v := by
  change (∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
    (partitionData B S C hC hCU).val i y • localConnections B S i σ y) v = _
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

theorem mem_domain_of_partition_support {i : Bool} {y : M}
    (hi : i ∈ (partitionData B S C hC hCU).val.finsupport y) : y ∈ largerDomains B S i :=
  (partitionData_subordinate B S C hC hCU) i
    (subset_closure (((partitionData B S C hC hCU).val.mem_finsupport y).mp hi))

theorem connection_complexLeibniz (f : M → ℂ) (σ : (y : M) → B.Fiber y)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)))
    (y : M) (v : TangentSpace (𝓡 4) y) :
    connection B S C hC hCU (fun z => f z • σ z) y v =
      f y • connection B S C hC hCU σ y v + (mvfderiv (𝓡 4) f y v) • σ y := by
  rw [connection_apply, connection_apply]
  calc
    _ = ∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
        (partitionData B S C hC hCU).val i y •
          (f y • localConnections B S i σ y v + (mvfderiv (𝓡 4) f y v) • σ y) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [localConnections_complexLeibniz B S i y (mem_domain_of_partition_support B S C hC hCU hi)
        f σ hf hσ v]
    _ = f y • (∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
          (partitionData B S C hC hCU).val i y • localConnections B S i σ y v) +
        (∑ i ∈ (partitionData B S C hC hCU).val.finsupport y, (partitionData B S C hC hCU).val i y) •
          ((mvfderiv (𝓡 4) f y v) • σ y) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact smul_comm _ _ _
    _ = _ := by rw [(partitionData B S C hC hCU).val.sum_finsupport y (mem_univ y), one_smul]

theorem connection_hermitian (σ τ : (y : M) → B.Fiber y)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)))
    (hτ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, τ y⟩ : TotalSpace SU2Model B.Fiber)))
    (y : M) (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v =
      inner ℂ (connection B S C hC hCU σ y v) (τ y) + inner ℂ (σ y) (connection B S C hC hCU τ y v) := by
  symm
  rw [← physicalHermitian_apply B y, ← physicalHermitian_apply B y,
    connection_apply, connection_apply, realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
        (partitionData B S C hC hCU).val i y • (mvfderiv (𝓡 4) (fun z => inner ℂ (σ z) (τ z)) y v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [physicalHermitian_apply, physicalHermitian_apply,
        ← localConnections_hermitian B S i y (mem_domain_of_partition_support B S C hC hCU hi) σ τ
          hσ hτ v]
    _ = _ := by rw [← Finset.sum_smul, (partitionData B S C hC hCU).val.sum_finsupport y (mem_univ y), one_smul]

theorem connection_determinant (σ τ : (y : M) → B.Fiber y)
    (hσ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, σ y⟩ : TotalSpace SU2Model B.Fiber)))
    (hτ : ContMDiff (𝓡 4) IF ∞ (fun y => (⟨y, τ y⟩ : TotalSpace SU2Model B.Fiber)))
    (y : M) (v : TangentSpace (𝓡 4) y) :
    mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v =
      B.determinant y ![connection B S C hC hCU σ y v, τ y] +
        B.determinant y ![σ y, connection B S C hC hCU τ y v] := by
  symm
  rw [← physicalDeterminant_apply B y, ← physicalDeterminant_apply B y,
    connection_apply, connection_apply, realBilinear_weighted_sum]
  calc
    _ = ∑ i ∈ (partitionData B S C hC hCU).val.finsupport y,
        (partitionData B S C hC hCU).val i y • (mvfderiv (𝓡 4) (fun z => B.determinant z ![σ z, τ z]) y v) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [physicalDeterminant_apply, physicalDeterminant_apply,
        ← localConnections_determinant B S i y (mem_domain_of_partition_support B S C hC hCU hi) σ τ
          hσ hτ v]
    _ = _ := by rw [← Finset.sum_smul, (partitionData B S C hC hCU).val.sum_finsupport y (mem_univ y), one_smul]


end KnotHolonomy.ContractRevision20261027.NativeActualProtectedSU2Connection

end -- original noncomputable section
end -- isolated source body

/- Exact frozen SOURCE-passed body: parallel004. -/
section

/-! Actual same-object parallel reduction. Every local section, open domain,
closed protection set and partition comes from the original G/E/B/hB. The
result is smooth on all original Ambient d, satisfies all original SU(2) laws,
and preserves the original actualBoundaryNormalReduction on its whole original
chosen neighborhood. It also equals the actual relative-section flat connection
on both whole original closed ends (including all nonnegative times). The
subsequent prescribed-end coefficient correction is still necessary. EndReference is a subsequent obligation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeAmbientSection NativeActualSectionNormalSupport
open NativeActualRelativeNormalReduction
open NativeActualBoundaryRelativeReduction NativeActualSectionUnitaryFrame
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261027
open NativeSmoothUnitarySectionConnection NativeActualUnitaryConnectionCompatibility

namespace KnotHolonomy.ContractRevision20261027.NativeActualParallelBoundaryReduction
universe u
variable {K : Representative} {d : ImmersedDisk K}

def firstProjection : SU2Model →L[ℝ] SU2Model :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => ℂ) 0).smulRight
    (EuclideanSpace.basisFun (Fin 2) ℂ 0)).restrictScalars ℝ

theorem firstProjection_apply (v : SU2Model) :
    firstProjection v = v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0 := rfl

/-- The already constructed genuine relative section with its actual nonzero domain. -/
def sectionData (G : Geometry d) (E : FramedSU2Bundle.{u} d G) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) _
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact ({
    sectionValue := actualRelativeAmbientSection G E
    section_smooth := actualRelativeAmbientSection_smooth G E
    domain := actualSectionNonzeroDomain G E
    nonzero := fun q => (actualSectionNonzeroDomain_mem G E q.val).mp q.property
  } : NativeSmoothUnitarySectionConnection.Data E.bundle)

/-- No reference-existence premise is introduced: the actual G/E/B/hB suppliers
construct all fields, and literal original ParallelReduction is proved below. -/
def data (G : Geometry d) (E : FramedSU2Bundle.{u} d G)
    (nu ell : ℕ) (B : ASDReference.BoundaryConnections (K := K))
    (hB : ASDReference.BoundaryNormalForm nu ell B) := by
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : LocallyCompactSpace (Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) _
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let S := sectionData G E
  let N := actualBoundaryNormalNeighborhood G E nu ell B hB
  let R := actualBoundaryNormalReduction G E nu ell B hB
  let C : Set (Ambient d) := closure (N : Set (Ambient d)) ∪
    (originalClosedEnd d false ∪ originalClosedEnd d true)
  have hC : IsClosed C := isClosed_closure.union
    ((originalClosedEnd_isClosed d false).union (originalClosedEnd_isClosed d true))
  have hCU : C ⊆ S.domain := by
    intro q hq
    rcases hq with hn | he
    · exact ((actualBoundaryNormalNeighborhood_closure_properties G E nu ell B hB).1 hn).1
    · rcases he with hfalse | htrue
      · exact actualSectionNonzeroDomain_originalClosedEnd G E false hfalse
      · exact actualSectionNonzeroDomain_originalClosedEnd G E true htrue
  have hNU : (N : Set (Ambient d)) ⊆ S.domain := fun _ hq => hCU (Or.inl (subset_closure hq))
  let Abar : ASDReference.AmbientConnection E :=
    NativeActualProtectedSU2Connection.connection E.bundle S C hC hCU
  have hsm : CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ :=
    NativeActualProtectedSU2Connection.connection_smooth E.bundle S C hC hCU
  have hSU : ASDReference.AmbientSU2Condition E Abar := by
    refine ⟨?_, ?_, ?_⟩
    · intro f σ hf hσ y v
      exact NativeActualProtectedSU2Connection.connection_complexLeibniz E.bundle S C hC hCU f σ hf hσ y v
    · intro σ τ hσ hτ y v
      exact NativeActualProtectedSU2Connection.connection_hermitian E.bundle S C hC hCU σ τ hσ hτ y v
    · intro σ τ hσ hτ y v
      exact NativeActualProtectedSU2Connection.connection_determinant E.bundle S C hC hCU σ τ hσ hτ y v
  have heq (σ : (q : Ambient d) → E.AmbientFiber q) (q : Ambient d) (hq : q ∈ N) :
      Abar σ q = localConnection E.bundle S σ q :=
    NativeActualProtectedSU2Connection.connection_eq_flat E.bundle S C hC hCU
      σ q (Or.inl (subset_closure hq))
  have hend (side : Bool) (σ : (q : Ambient d) → E.AmbientFiber q)
      (q : Ambient d) (hq : q ∈ originalClosedEnd d side) :
      Abar σ q = localConnection E.bundle S σ q := by
    apply NativeActualProtectedSU2Connection.connection_eq_flat E.bundle S C hC hCU σ q
    apply Or.inr
    cases side
    · exact Or.inl hq
    · exact Or.inr hq
  have hc (q : S.domain) (v : E.AmbientFiber q.val) :
      coordinateMap E.bundle S q.val v = actualRelativeUnitaryCoordinates G E q v := by
    simp only [coordinateMap, dif_pos q.property]
    rfl
  have hf (q : S.domain) (v : SU2Model) :
      frameMap E.bundle S q.val v = actualRelativeUnitaryFrame G E q v := by
    simp only [frameMap, dif_pos q.property]
    rfl
  have hproj (q : S.domain) (v : E.AmbientFiber q.val) :
      actualRelativeAmbientProjector G E q.val v =
        frameMap E.bundle S q.val (firstProjection (coordinateMap E.bundle S q.val v)) := by
    rw [hc q v, hf q, firstProjection_apply]
    have h := actualRelativeUnitaryFrame_projection G E q (actualRelativeUnitaryCoordinates G E q v)
    simpa only [actualRelativeUnitaryFrame, LinearIsometryEquiv.symm_apply_apply] using h
  have hpar : ASDReference.ParallelReduction E R Abar := by
    intro σ hσ q v
    have hqN : q.val ∈ N := q.property
    have hqU : q.val ∈ S.domain := hNU hqN
    have hcoeff := coefficientSection_mdifferentiableAt E.bundle S σ hqU
      (hσ.mdifferentiableAt (by simp))
    have hnear : coefficientSection E.bundle S (ASDReference.projectedSection E R σ) =ᶠ[𝓝 q.val]
        (fun z => firstProjection (coefficientSection E.bundle S σ z)) := by
      filter_upwards [N.isOpen.mem_nhds hqN] with z hz
      have hzU : z ∈ S.domain := hNU hz
      have hval : ASDReference.projectedSection E R σ z = actualRelativeAmbientProjector G E z (σ z) := by
        have hzR : z ∈ R.neighborhood := hz
        simp only [ASDReference.projectedSection, dif_pos hzR]
        rfl
      change coordinateMap E.bundle S z (ASDReference.projectedSection E R σ z) = _
      rw [hval, hproj ⟨z, hzU⟩ (σ z), coordinateMap_frameMap E.bundle S z hzU]
      rfl
    rw [heq (ASDReference.projectedSection E R σ) q.val hqN, heq σ q.val hqN]
    change frameMap E.bundle S q.val
      (mvfderiv (𝓡 4) (coefficientSection E.bundle S (ASDReference.projectedSection E R σ)) q.val v) =
        actualRelativeAmbientProjector G E q.val
          (frameMap E.bundle S q.val (mvfderiv (𝓡 4) (coefficientSection E.bundle S σ) q.val v))
    rw [actual_mvfderiv_congr hnear,
      KnotHolonomy.Dots.Development.GaugeGeometry.clm_mvfderiv_comp (𝓡 4) firstProjection hcoeff]
    have h := hproj ⟨q.val, hqU⟩
      (frameMap E.bundle S q.val (mvfderiv (𝓡 4) (coefficientSection E.bundle S σ) q.val v))
    rw [coordinateMap_frameMap E.bundle S q.val hqU] at h
    exact h.symm
  exact (⟨Abar, hsm, hSU, hpar, hend⟩ : {Abar : ASDReference.AmbientConnection E //
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
    ASDReference.AmbientSU2Condition E Abar ∧
    ASDReference.ParallelReduction E (actualBoundaryNormalReduction G E nu ell B hB) Abar ∧
    ∀ (side : Bool) (σ : (q : Ambient d) → E.AmbientFiber q)
      (q : Ambient d), q ∈ originalClosedEnd d side →
      Abar σ q = localConnection E.bundle (sectionData G E) σ q})

end KnotHolonomy.ContractRevision20261027.NativeActualParallelBoundaryReduction

end -- original noncomputable section
end -- isolated source body
