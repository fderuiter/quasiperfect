-- UALBF: Universal Arithmetic Lower Bound Framework
-- Root import file for the Lean 4 proof library

-- Layer 0: Definitions
import UALBF.Basic

-- Layer 1: Pure Mathematics (no QPN hypothesis)
import UALBF.Pure.Arithmetic
import UALBF.Pure.RationalBounds
import UALBF.Pure.EulerProduct
import UALBF.Pure.Cyclotomic
import UALBF.Pure.CyclotomicAlgebra
import UALBF.Pure.Zsigmondy
import UALBF.Pure.Fixed64
import UALBF.Pure.ABCConjecture
import UALBF.Pure.MultiplicativeOrder
import UALBF.Pure.QuadraticObstruction
import UALBF.Pure.DiophantinePower
import UALBF.Pure.ProductMinimization

-- Layer 2: QPN Theory (requires IsQuasiperfect)
import UALBF.QPN.BasicProperties
import UALBF.QPN.ABCBridge
import UALBF.QPN.Obstruction
import UALBF.QPN.Valuation
import UALBF.QPN.ValuationObstruction
import UALBF.QPN.ValuationOrderCore
import UALBF.QPN.ValuationOrderCert
import UALBF.QPN.TouchardQPN
import UALBF.QPN.PrasadSunitha
import UALBF.QPN.BaselineLowerBound
import UALBF.QPN.AbundancyBound
import UALBF.QPN.Coprime3Omega9Cert
import UALBF.QPN.AnalyticalLowerBound
import UALBF.QPN.SmoothnessStraddleCore
import UALBF.QPN.SmoothnessStraddleVerifier
import UALBF.QPN.SmoothnessBound
import UALBF.QPN.LargestPrimeFactor
import UALBF.QPN.SmallestPrimeBound
import UALBF.QPN.MultiplicityBounds
import UALBF.QPN.Div3Omega8Core
import UALBF.QPN.Div3Omega8Verifier
import UALBF.QPN.SigmaDiophantine

-- Layer 3: Engine Verification
import UALBF.Engine.SearchState
import UALBF.Engine.Bipartition
import UALBF.Engine.SieveSoundness
import UALBF.Engine.CyclotomicGraph
import UALBF.Engine.Obstruction
import UALBF.Engine.SearchMonad
import UALBF.BloomFilter

-- FFI: C-linkage exports
import UALBF.FFI
import UALBF.Engine.Mod3Bridge
import UALBF.Engine.Mod5Bridge
import UALBF.Engine.TouchardBridge
import UALBF.Engine.Mod1155Bridge

-- Layer 4: Standalone Proof-Tree Certificate Verifier
import UALBF.Certificate.Schema
import UALBF.Certificate.Core
import UALBF.Certificate.Checker
import UALBF.Certificate.StreamChecker
import UALBF.Certificate.Soundness
import UALBF.Certificate.Bound10Cert
import UALBF.Certificate.WitnessCore
import UALBF.Certificate.WitnessSoundness
