import NlTax.Basic
import NlTax.Box1.Tarief
import NlTax.Box1.EigenWoning
import NlTax.Box1.Winst
import NlTax.Box1.Inkomensvoorzieningen
import NlTax.Box1.Verliezen
import NlTax.PersoonsgebondenAftrek
import NlTax.Heffingskortingen
import NlTax.Box2.AanmerkelijkBelang
import NlTax.Box3.Forfaitair
import NlTax.Box3.Tegenbewijs
import NlTax.Box3.WerkelijkRendement
import NlTax.Inkomstenbelasting
import NlTax.Toeslagen.Awir
import NlTax.Toeslagen.Zorgtoeslag
import NlTax.Toeslagen.KindgebondenBudget
import NlTax.Toeslagen.Huurtoeslag
import NlTax.Toeslagen.Kinderopvangtoeslag
import NlTax.Toeslagen.Partnerbegrip
import NlTax.Toeslagen
import NlTax.Tests.Tarief
import NlTax.Tests.EigenWoning
import NlTax.Tests.Heffingskortingen
import NlTax.Tests.Box2
import NlTax.Tests.Box3
import NlTax.Tests.WerkelijkRendement
import NlTax.Tests.Winst
import NlTax.Tests.Inkomensvoorzieningen
import NlTax.Tests.Verliezen
import NlTax.Tests.PersoonsgebondenAftrek
import NlTax.Tests.Toeslagen
import NlTax.Theorems.Tarief
import NlTax.Theorems.Heffingskortingen
import NlTax.Theorems.MarginaleDruk
import NlTax.Theorems.EigenWoning
import NlTax.Theorems.Box3
import NlTax.Theorems.WerkelijkRendement
import NlTax.Theorems.Box3Vrijstellingen
import NlTax.Theorems.Eigenwoningschuld
import NlTax.Theorems.Indexatie
import NlTax.Theorems.WerkelijkRendementExtra
import NlTax.Theorems.Box2
import NlTax.Theorems.Winst
import NlTax.Theorems.Inkomensvoorzieningen
import NlTax.Theorems.Verliezen
import NlTax.Theorems.PersoonsgebondenAftrek
import NlTax.Theorems.Toeslagen
import NlTax.Theorems.Loon2027
import NlTax.Theorems.Jaar2027
import NlTax.Meta.Audit

/-! Audit, during the build, of every module in the imports above (see `NlTax.Meta.Audit`).
`scripts/check.sh` fails when a file under `NlTax/` is missing from them. -/

#audit_nltax
