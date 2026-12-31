import KnotHolonomy.ProofExecution20261113.OriginalOneBufferedPlateauReadsTheActualFixedPhysicalAtomAndEveryNearbyUnscaledTransport
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSmoothAtomOnATimeSubdivisionHasAllItsLiftVelocitiesAndCommonEndpointCharts
import KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
set_option synthInstance.maxHeartbeats 1400000
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open B2853ActualLoopImageCutoffs
set_option maxHeartbeats 261000000
set_option maxRecDepth 77000
set_option synthInstance.maxHeartbeats 3100000
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalOneBufferedPlateauReadsTheActualFixedPhysicalAtomAndEveryNearbyUnscaledTransport OriginalTheActualSmoothAtomOnATimeSubdivisionHasAllItsLiftVelocitiesAndCommonEndpointCharts
open private positive_piece_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalControlOfTheActualUniformVelocityLimitFromAllTheCompressedIntervalsIncludingCollapsedPieces
set_option maxHeartbeats 365000000
set_option maxRecDepth 108000
set_option synthInstance.maxHeartbeats 3700000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheUnscaledAtomAndAllItsLocalTimeAndJointMapsShareOneOpenPlateau

universe u

/-- Certify membership at an arbitrary time by using a piece of positive
length. No division by the length of a collapsed interval is needed. -/
private theorem path_in_plateau
    {Y : Type*} {J : Type*}
    (W : Set Y) (O : J → Set Y)
    (K : Set (Model 4)) (path : Model 4 → ℝ → Y)
    (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J)
    (Z : ℕ → Set (Model 4 × ℝ))
    (hsub : ∀ j, O j ⊆ W)
    (ht0 : t 0 = 0) (ht1 : t (N+1) = 1) :
    let I₀ := Icc (0 : ℝ) 1
    let s := fun (j : ℕ) (r : ℝ) => t j + r * (t (j+1) - t j)
    let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
    (∀ j ≤ N, K ×ˢ I₀ ⊆ Z j ∧ MapsTo (q j) (Z j) (O (i j))) →
    ∀ x ∈ K, MapsTo (path x) I₀ W := by
  intro I₀ s q hpieces x hx τ hτ
  obtain ⟨j, hj, _, r, hr, heq⟩ :=
    positive_piece_coordinates t N ht0 ht1 τ hτ
  have hstrip : (x,r) ∈ K ×ˢ I₀ := ⟨hx, hr⟩
  obtain ⟨hZ, hq⟩ := hpieces j hj
  have hmem : q j (x,r) ∈ O (i j) := hq (hZ hstrip)
  have htime : s j r = τ := heq
  change path x (s j r) ∈ O (i j) at hmem
  rw [htime] at hmem
  exact hsub (i j) hmem

/-- At zero the extra domain is on the left. At the final time it is on
the right. When N is zero the same piece supplies both internal sides. -/
private theorem both_domains_at_joint
    {Y : Type*} {J : Type*}
    (O : J → Set Y) (b : J)
    (K : Set (Model 4)) (path : Model 4 → ℝ → Y)
    (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J)
    (ht0 : t 0 = 0) (ht1 : t (N+1) = 1)
    (hinterior : ∀ j < N, ∀ x ∈ K,
      path x (t (j+1)) ∈ O (i j) ∩ O (i (j+1)))
    (hends : ∀ x ∈ K,
      path x 0 ∈ O (i 0) ∩ O b ∧ path x 1 ∈ O (i N) ∩ O b) :
    let left := fun j => Nat.casesOn j b i
    let right := fun j => if j ≤ N then i j else b
    let joint := fun j x => path x (t j)
    ∀ j ≤ N+1, MapsTo (joint j) K (O (left j) ∩ O (right j)) := by
  intro left right joint j hj x hx
  cases j with
  | zero =>
    have hleft : left 0 = b := rfl
    have hright : right 0 = i 0 := ite_eq_left (Nat.zero_le N)
    have htime : joint 0 x = path x 0 := congrArg (path x) ht0
    rw [hleft, hright, htime]
    have hfirst := (hends x hx).1
    exact ⟨hfirst.2, hfirst.1⟩
  | succ n =>
    have hleft : left (n+1) = i n := rfl
    by_cases hn : n+1 ≤ N
    · have hright : right (n+1) = i (n+1) := ite_eq_left hn
      rw [hleft, hright]
      exact hinterior n hn x hx
    · have hnN : n = N := by omega
      subst n
      have hright : right (N+1) = b := ite_eq_right hn
      have htime : joint (N+1) x = path x 1 := congrArg (path x) ht1
      rw [hleft, hright, htime]
      exact (hends x hx).2

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The fixed time may be an endpoint. The open parameter-time domain
contains the full closed interval over every admissible parameter. -/
private theorem smooth_fixed_time
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (k : Fin X.arity) (D : Set (Model 4)) (z : Model 4 → Model 4)
    (hz : ContDiffOn ℝ ∞ z D) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let C := D ∩ z ⁻¹' X.parameterOpen
    ∀ r ∈ Icc (0 : ℝ) 1,
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞
        (fun x => X.Q k (z x, r)) C := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro C r hr
  let L := fun x => (z x, r)
  have hsub : C ⊆ D := fun _ hx => hx.1
  have hzC : ContDiffOn ℝ ∞ z C := hz.mono hsub
  have hL : ContDiffOn ℝ ∞ L C :=
    hzC.prodMk contDiffOn_const
  have hLt : MapsTo L C X.parameterTimeOpen := by
    intro x hx
    have hparam : z x ∈ X.parameterOpen := hx.2
    exact X.time_covers_core ⟨hparam, hr⟩
  exact (X.smoothQ k).comp hL.contMDiffOn hLt

/-- The two sides use the same smooth map. Restrict its domain by the
preimage of the intersection so no equality of chart indices is needed. -/
private theorem joint_neighborhoods
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (J : Type u) (O : J → Set (P S))
    (k : Fin X.arity) (D K : Set (Model 4)) (z : Model 4 → Model 4)
    (N : ℕ) (t : ℕ → ℝ) (left right : ℕ → J)
    (hO : ∀ j, IsOpen (O j))
    (hD : IsOpen D) (hz : ContDiffOn ℝ ∞ z D)
    (hKD : K ⊆ D) (hzK : MapsTo z K X.parameterOpen)
    (ht : ∀ j, t j ∈ Icc (0 : ℝ) 1) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let joint := fun j x => X.Q k (z x, t j)
    (∀ j ≤ N+1, MapsTo (joint j) K (O (left j) ∩ O (right j))) →
    ∃ Ω : ℕ → Set (Model 4), ∀ j ≤ N+1,
      IsOpen (Ω j) ∧ K ⊆ Ω j ∧
      ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
      MapsTo (joint j) (Ω j) (O (left j)) ∧
      MapsTo (joint j) (Ω j) (O (right j)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro joint hBoth
  let C := D ∩ z ⁻¹' X.parameterOpen
  have hC : IsOpen C :=
    hz.continuousOn.isOpen_inter_preimage hD X.parameter_isOpen
  have hKC : K ⊆ C := by
    intro x hx
    exact ⟨hKD hx, hzK hx⟩
  let V := fun j => O (left j) ∩ O (right j)
  let Ω := fun j => C ∩ joint j ⁻¹' V j
  refine ⟨Ω, ?_⟩
  intro j hj
  have hSmooth : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) C :=
    smooth_fixed_time S X k D z hz (t j) (ht j)
  have hV : IsOpen (V j) := (hO (left j)).inter (hO (right j))
  have hopen : IsOpen (Ω j) :=
    hSmooth.continuousOn.isOpen_inter_preimage hC hV
  have hKΩ : K ⊆ Ω j := by
    intro x hx
    exact ⟨hKC hx, hBoth j hj hx⟩
  have hΩC : Ω j ⊆ C := fun _ hx => hx.1
  have hLeft : MapsTo (joint j) (Ω j) (O (left j)) := by
    intro x hx
    have hVx : joint j x ∈ V j := hx.2
    exact hVx.1
  have hRight : MapsTo (joint j) (Ω j) (O (right j)) := by
    intro x hx
    have hVx : joint j x ∈ V j := hx.2
    exact hVx.2
  exact ⟨hopen, hKΩ, hSmooth.mono hΩC, hLeft, hRight⟩

theorem the_fixed_plateau_has_the_actual_endpoint_transports_and_finitely_many_smooth_pieces_with_two_sided_joints :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let c := extChartAt (𝓡 4) X.baseChart
    let I₀ := Icc (0 : ℝ) 1
    let γ := fun (i : Fin X.arity) (z : Model 4) (r : ℝ) => X.Q i (z,r)
    ∃ (W : Set (P S)) (θ : P S → ℝ),
      IsOpen W ∧ originalWholeLoopImage S X ⊆ W ∧ W ⊆ complementFrameDomain E X.frameChart ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart θ j)) ∧
      (∀ q ∈ W, θ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      (∀ (A : ASDConfiguration.SmoothSU2Connection E) (T : ASDClosedGraph.TwoForm E),
      fixedPhysicalAtomRead S X A T →
      let R := fun i z r => cutColumnMatrix E X.frameChart θ A (γ i z r)
        (realCurveTangent (𝓡 4) (γ i z) r)
      ∃ (H : P S → Fin X.arity → SU2) (U : Fin X.arity → Model 4 → ℝ → Matrix2),
        T = localBodyAtom S X.ζ X.η
          (fun q => (normalizedActualAdjointFrame E X.frameChart q).symm (X.Φ (H q))) ∧
        (∀ q i, U i (c q) 1 = (H q i : Matrix2)) ∧
        ∀ i z, MapsTo (γ i z) I₀ W →
          U i z 0 = 1 ∧ ∀ r ∈ I₀, U i z r ∈ SU2 ∧
            HasDerivWithinAt (U i z) (-(R i z r * U i z r)) I₀ r) ∧
      ∀ (J : Type u) (O : J → Set (P S)),
      (∀ j, IsOpen (O j) ∧ O j ⊆ W) →
      (∀ q ∈ originalWholeLoopImage S X, ∃ j, q ∈ O j) →
      ∀ p ∈ tsupport X.ζ, ∀ (k : Fin X.arity) (b : J), p ∈ O b →
      ∀ (a : Model 4) (D : Set (Model 4)) (z : Model 4 → Model 4),
      IsOpen D → a ∈ D → ContDiffOn ℝ ∞ z D → z a = c p →
      let path := fun x => γ k (z x)
      ∃ (N : ℕ) (t : ℕ → ℝ) (i : ℕ → J) (d : ℝ)
        (Z : ℕ → Set (Model 4 × ℝ)) (Ω : ℕ → Set (Model 4)),
        let K := Metric.closedBall a (2*d)
        let speed := fun j => t (j+1) - t j
        let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
        let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
        let left := fun j => Nat.casesOn j b i
        let right := fun j => if j ≤ N then i j else b
        let joint := fun j x => path x (t j)
        0 < d ∧ K ⊆ D ∧ t 0 = 0 ∧ t (N+1) = 1 ∧
        (∀ j ≤ N, 0 ≤ speed j ∧ speed j ≤ 1 ∧ s j 0 = t j ∧ s j 1 = t (j+1) ∧
          MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r)) ∧
        (∀ j ≤ N, IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
          ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧ MapsTo (q j) (Z j) (O (i j))) ∧
        (∀ j ≤ N+1, IsOpen (Ω j) ∧ K ⊆ Ω j ∧
          ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (joint j) (Ω j) ∧
          MapsTo (joint j) (Ω j) (O (left j)) ∧ MapsTo (joint j) (Ω j) (O (right j))) ∧
        (∀ x ∈ K, MapsTo (path x) I₀ W) ∧
        (∀ x ∈ K, ∀ y ∈ tsupport X.ζ, z x = c y → path x 0 = y ∧ path x 1 = y) ∧
        ∀ x ∈ Metric.closedBall a d, ∀ h : Model 4, ‖h‖ ≤ d → x+h ∈ K := by
  intro Knot disk ν omega S X E c I₀ γ
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨W, θ, hW, hImage, hFrame, hCols, hGerm, hTransport⟩ :=
    one_open_plateau_before_the_connection_supplies_the_original_atom_and_the_actual_uncorrected_paths
      S X
  refine ⟨W, θ, hW, hImage, hFrame, hCols, hGerm, hTransport, ?_⟩
  intro J O hO hcover p hp k b hpb a D z hD ha hz hza path
  have hopen : ∀ j, IsOpen (O j) := fun j => (hO j).1
  have hsub : ∀ j, O j ⊆ W := fun j => (hO j).2
  -- The geometric part of the subdivision is independent of the reading.
  let H : J → P S → Model 4 := fun _ _ => 0
  have hH : ∀ j, ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (H j) (O j) := by
    intro j
    exact contMDiffOn_const
  obtain ⟨N, t, i, d, Z, hd, hKD, hzK, ht0, ht1, _, ht,
      hpieces, hinterior, hends, hbase, hbuf⟩ :=
    the_original_atom_has_one_buffered_partition_with_smooth_lifts_and_velocities_near_each_supported_parameter
      S X J O H hopen hH hcover p hp k a D z (O b) hD ha hz hza (hopen b) hpb
  let K := Metric.closedBall a (2*d)
  let speed := fun j => t (j+1) - t j
  let s := fun (j : ℕ) (r : ℝ) => t j + r * speed j
  let q := fun j (y : Model 4 × ℝ) => path y.1 (s j y.2)
  let left : ℕ → J := fun j => Nat.casesOn j b i
  let right := fun j => if j ≤ N then i j else b
  let joint := fun j x => path x (t j)
  have hscale : ∀ j ≤ N,
      0 ≤ speed j ∧ speed j ≤ 1 ∧
      s j 0 = t j ∧ s j 1 = t (j+1) ∧
      MapsTo (s j) I₀ I₀ ∧ (∀ r, HasDerivAt (s j) (speed j) r) := by
    intro j hj
    obtain ⟨hl, hu, hs0, hs1, hs, hdj, _⟩ := hpieces j hj
    exact ⟨hl, hu, hs0, hs1, hs, hdj⟩
  have hlocal : ∀ j ≤ N,
      IsOpen (Z j) ∧ K ×ˢ I₀ ⊆ Z j ∧
      ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (q j) (Z j) ∧
      MapsTo (q j) (Z j) (O (i j)) := by
    intro j hj
    obtain ⟨_, _, _, _, _, _, hZ, hstrip, _, hq, hmap, _⟩ := hpieces j hj
    exact ⟨hZ, hstrip, hq, hmap⟩
  have hpaths : ∀ x ∈ K, MapsTo (path x) I₀ W := by
    apply path_in_plateau W O K path N t i Z hsub ht0 ht1
    intro j hj
    obtain ⟨_, hstrip, _, hmap⟩ := hlocal j hj
    exact ⟨hstrip, hmap⟩
  have hBoth : ∀ j ≤ N+1,
      MapsTo (joint j) K (O (left j) ∩ O (right j)) :=
    both_domains_at_joint O b K path N t i ht0 ht1 hinterior hends
  obtain ⟨Ω, hΩ⟩ :=
    joint_neighborhoods S X J O k D K z N t left right
      hopen hD hz hKD hzK ht hBoth
  exact ⟨N, t, i, d, Z, Ω, hd, hKD, ht0, ht1, hscale, hlocal, hΩ, hpaths, hbase, hbuf⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheUnscaledAtomAndAllItsLocalTimeAndJointMapsShareOneOpenPlateau
